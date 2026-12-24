import Sym
/-!
Familia D: puntos de paso de los dos colores a la vez en un conjunto equilibrado. No usa Mathlib.
Traducción de `../k46/dos_colores.py`.

Nombres, en orden: cuatro testigos anteriores (0…3), `x` puntos de paso de copa, `y` puntos de paso
de tapa y cuatro posteriores. El primero de todos los puntos de paso es de copa y termina una
cinco-copa con los cuatro primeros; el último empieza una cinco-cadena con los cuatro finales, copa
si `cup` y tapa si no. Solo es libre el orden entre puntos de paso de distinto color. Los rangos,
entrantes y salientes, se miden en todo el conjunto equilibrado.
-/
namespace GenD
open Sym

structure Par where
  x : Nat
  y : Nat
  cup : Bool   -- color del último punto de paso
  deriving DecidableEq, Repr

/-- `c = true` es copa; `c = false`, tapa. -/
inductive Atom where
  | tru
  | before (i j : Nat)
  | turn (i j k : Nat)
  | incoming (c : Bool) (i j d : Nat)
  | outgoing (c : Bool) (i j d : Nat)
  | ends (c : Bool) (i k : Nat)
  | four (c : Bool) (i j k : Nat)
  deriving DecidableEq, Hashable, Repr

abbrev L := Sym.Lit Atom
abbrev E := Sym.Ev Atom
def T : L := pos .tru
def F : L := T.neg
def add (c : List L) : List E :=
  if c.contains T then [] else [.clause (c.filter fun l => !(l == F))]

section
variable (p : Par)

def isP (i : Nat) : Bool := 4 ≤ i && i < 4 + p.x
def isQ (i : Nat) : Bool := 4 + p.x ≤ i && i < 4 + p.x + p.y
def ps : List Nat := upto 4 (4 + p.x)
def qs : List Nat := upto (4 + p.x) (4 + p.x + p.y)
def names : List Nat := List.range (8 + p.x + p.y)
/-- El último punto de paso de todos. -/
def last : Nat := if p.cup then 3 + p.x else 3 + p.x + p.y

/-- Orden de i < j. -/
def ordUp (i j : Nat) : L :=
  if isP p i && isQ p j then
    if i == 4 then T
    else if p.cup && i == 3 + p.x then F
    else if !p.cup && j == 3 + p.x + p.y then T
    else pos (.before i j)
  else T
def ord (i j : Nat) : L := if i < j then ordUp p i j else (ordUp p j i).neg

def turn (i j k : Nat) : L := let (a, b, c) := sort3 i j k; pos (.turn a b c)
def inc (c : Bool) (i j d : Nat) : L := if d ≤ 1 then T else if 5 ≤ d then F else pos (.incoming c i j d)
def out (c : Bool) (i j d : Nat) : L := if d ≤ 1 then T else if 5 ≤ d then F else pos (.outgoing c i j d)
def sg (g : List Nat) : L := match g with | [i, j, k] => turn i j k | _ => T
def ok (i j : Nat) : Bool := !(ord p i j == F)

def bOrder : List E :=
  (combs 2 (names p)).flatMap (fun
    | [i, j] => (match ordUp p i j with | ⟨true, .before i j⟩ => [Ev.decl (.before i j)] | _ => [])
    | _ => []) ++
  (combs 2 (ps p)).flatMap (fun
    | [i, j] => (qs p).flatMap fun q => add [(ord p j q).neg, ord p i q] | _ => []) ++
  (combs 2 (qs p)).flatMap fun
    | [q, r] => (ps p).flatMap fun i => add [(ord p i q).neg, ord p i r] | _ => []

def bTurns : List E :=
  (combs 3 (names p)).flatMap fun | [i, j, k] => [Ev.decl (.turn i j k)] | _ => []

def bChains : List E :=
  (combs 3 (List.range 5)).flatMap (fun g => add [sg g]) ++
  (combs 3 (last p :: upto (4 + p.x + p.y) (8 + p.x + p.y))).flatMap fun g => add [(sg g).col p.cup]

def bPair (i j : Nat) : List E :=
  if i == j || !ok p i j then [] else
  ([true, false].flatMap fun c =>
    ([2,3,4].flatMap fun d => [Ev.decl (.incoming c i j d)] ++ add [(inc c i j d).neg, inc c i j (d-1)]) ++
    ([2,3,4].flatMap fun d => [Ev.decl (.outgoing c i j d)] ++ add [(out c i j d).neg, out c i j (d-1)]) ++
    [2,3,4].flatMap fun d => add [(inc c i j d).neg, (out c i j (6-d)).neg]) ++
  (if isP p i then add [inc false i j 2] else []) ++ (if isP p j then add [out false i j 2] else []) ++
  (if isQ p i then add [inc true i j 2] else []) ++ (if isQ p j then add [out true i j 2] else [])

def bGrow (i j k : Nat) : List E :=
  let a := (ord p i j).neg; let b := (ord p j k).neg
  [true, false].flatMap fun c =>
    let s := (turn i j k).col c
    [1,2,3,4].flatMap fun d =>
      add [a, b, s.neg, (inc c i j d).neg, inc c j k (d+1)] ++
      add [a, b, s.neg, (out c j k d).neg, out c i j (d+1)] ++
      (if 1 < d then
        add [a, b, s.neg, (inc c i j d).neg, inc c i k d] ++ add [a, b, s.neg, (out c j k d).neg, out c i k d] ++
        add [a, b, s, (inc c i k d).neg, inc c i j d] ++ add [a, b, s, (out c i k d).neg, out c j k d] else [])

def bPacket (i j k l : Nat) : List E :=
  let a := (ord p i j).neg; let b := (ord p j k).neg; let d := (ord p k l).neg
  let u := turn i j k; let v := turn i j l; let w := turn i k l; let z := turn j k l
  ([(u,v,w),(u,v,z),(u,w,z),(v,w,z)].flatMap fun (e, f, g) =>
    add [a, b, d, e.neg, f, g.neg] ++ add [a, b, d, e, f.neg, g]) ++
  (if [i,j,k,l].all (isP p) then add [a, b, d, u, z] else []) ++
  (if [i,j,k,l].all (isQ p) then add [a, b, d, u.neg, z.neg] else []) ++
  [true, false].flatMap fun c =>
    let y := (z.col c).neg
    [Ev.decl (.ends c i l)] ++ add [a, b, d, (u.col c).neg, y, pos (.ends c i l)] ++
    [Ev.decl (.four c i k l)] ++ add [a, b, d, (u.col c).neg, y, pos (.four c i k l)] ++
    [Ev.decl (.four c i j k), Ev.decl (.ends (!c) i l)] ++
    add [a, b, d, (pos (.four c i j k)).neg, y, (pos (.ends (!c) i l)).neg]

end

/-- La fórmula completa, en bloques y en orden. -/
def blocks (p : Par) : List (Block Atom) :=
  [fun (_ : Unit) => [.decl .tru, .clause [T]], fun (_ : Unit) => bOrder p, fun (_ : Unit) => bTurns p,
   fun (_ : Unit) => bChains p] ++
  ((names p).flatMap fun i => (names p).map fun j (_ : Unit) => bPair p i j) ++
  ((combs 3 (names p)).map fun g (_ : Unit) =>
    (orders (ok p) 3 g).flatMap fun | [i, j, k] => bGrow p i j k | _ => []) ++
  ((combs 4 (names p)).map fun g (_ : Unit) =>
    (orders (ok p) 4 g).flatMap fun | [i, j, k, l] => bPacket p i j k l | _ => [])

end GenD

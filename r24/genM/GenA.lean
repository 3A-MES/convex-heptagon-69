import Sym
/-!
Generador en Lean de las familias de orden fijo I y Y de Ali Uyar (`arms` en r2_armpair.py,
commit 446dcfe6, licencia MIT). No usa Mathlib.

* I: cuatro puntos, `count` puntos de paso de una misma copa y cuatro más; los cinco primeros y
  los cinco últimos forman copa.
* Y: cuatro puntos, `count` puntos altos, un punto que empieza una cinco-tapa y sus otros cuatro.
-/
namespace GenA
open Sym

structure Par where
  through : Bool   -- `true` es la familia I; `false`, la Y
  count : Nat
  deriving DecidableEq, Repr

inductive Atom where
  | tru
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

def isHigh (i : Nat) : Bool := 4 ≤ i && i < 4 + p.count
/-- El último punto del núcleo, donde empieza la cadena final. -/
def last : Nat := if p.through then 3 + p.count else 4 + p.count
def names : List Nat := List.range (last p + 5)

def turn (i j k : Nat) : L := pos (.turn i j k)
def inc (c : Bool) (i j d : Nat) : L := if d ≤ 1 then T else if 5 ≤ d then F else pos (.incoming c i j d)
def out (c : Bool) (i j d : Nat) : L := if d ≤ 1 then T else if 5 ≤ d then F else pos (.outgoing c i j d)
def sg (g : List Nat) : L := match g with | [i, j, k] => turn i j k | _ => T

def bTurns : List E :=
  (combs 3 (names p)).flatMap fun | [i, j, k] => [Ev.decl (.turn i j k)] | _ => []

def bChains : List E :=
  (combs 3 (List.range 5)).flatMap (fun g => add [sg g]) ++
  (combs 3 (upto (last p) (last p + 5))).flatMap fun g => add [(sg g).col p.through]

def bPair (i j : Nat) : List E :=
  ([true, false].flatMap fun c =>
    ([2,3,4].flatMap fun d => [Ev.decl (.incoming c i j d)] ++ add [(inc c i j d).neg, inc c i j (d-1)]) ++
    ([2,3,4].flatMap fun d => [Ev.decl (.outgoing c i j d)] ++ add [(out c i j d).neg, out c i j (d-1)]) ++
    [2,3,4].flatMap fun d => add [(inc c i j d).neg, (out c i j (6-d)).neg]) ++
  (if isHigh p i then add [inc false i j 2] else []) ++
  (if p.through && isHigh p j then add [out false i j 2] else []) ++
  (if !p.through && j ≤ last p then add [(inc false i j 4).neg] ++
    (if j == last p then add [out true i j 2] else []) else [])

def bGrow (i j k : Nat) : List E :=
  [true, false].flatMap fun c =>
    let u := (turn i j k).col c
    [1,2,3,4].flatMap fun d =>
      add [u.neg, (inc c i j d).neg, inc c j k (d+1)] ++ add [u.neg, (out c j k d).neg, out c i j (d+1)]

def bPacket (i j k l : Nat) : List E :=
  let u := turn i j k; let v := turn i j l; let w := turn i k l; let x := turn j k l
  ([(u,v,w),(u,v,x),(u,w,x),(v,w,x)].flatMap fun (a, b, d) => add [a.neg, b, d.neg] ++ add [a, b.neg, d]) ++
  (if isHigh p i && isHigh p j && isHigh p k && l ≤ last p then add [u, x] else []) ++
  [true, false].flatMap fun c =>
    let y := (x.col c).neg
    [Ev.decl (.ends c i l)] ++ add [(u.col c).neg, y, pos (.ends c i l)] ++
    [Ev.decl (.four c i k l)] ++ add [(u.col c).neg, y, pos (.four c i k l)] ++
    [Ev.decl (.four c i j k), Ev.decl (.ends (!c) i l)] ++
    add [(pos (.four c i j k)).neg, y, (pos (.ends (!c) i l)).neg]

end

/-- La fórmula completa, en bloques y en orden. -/
def blocks (p : Par) : List (Block Atom) :=
  [fun (_ : Unit) => [.decl .tru, .clause [T]], fun (_ : Unit) => bTurns p, fun (_ : Unit) => bChains p] ++
  ((combs 2 (names p)).map fun g (_ : Unit) => match g with | [i, j] => bPair p i j | _ => []) ++
  ((combs 3 (names p)).map fun g (_ : Unit) => match g with | [i, j, k] => bGrow i j k | _ => []) ++
  ((combs 4 (names p)).map fun g (_ : Unit) => match g with | [i, j, k, l] => bPacket p i j k l | _ => [])

end GenA

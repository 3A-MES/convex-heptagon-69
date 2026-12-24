import Sym
/-!
Generador en Lean de las familias M, S y L de Ali Uyar (`balance` en r2_balance.py, commit
446dcfe6, licencia MIT): un núcleo de `size` puntos, `h` de ellos altos, y los puntos que lo
acompañan. No usa Mathlib. Átomos simbólicos, como en `../genG/GenG.lean`.

* M: cuatro marcas en tapa entre los puntos del núcleo y cuatro puntos finales en copa.
* S: sin marcas; cuatro puntos finales en tapa.
* L: sin marcas; doce puntos posteriores.
* C: variante propia (`../k46/m_completa.py`). Las marcas son los `h` puntos de paso de tapa, sin
  cuatro en copa; no hay cuatro altos en tapa; cada alto termina una cinco-copa cuyo penúltimo
  punto no es alto, y ningún par que llega a una marca termina una cinco-copa.

`blocks p` da las declaraciones y cláusulas en el mismo orden que los programas en Python;
`comparar_m.py` contrasta las huellas de los ficheros.
-/
namespace GenM
open Sym

inductive Task where | M | S | L | C
  deriving DecidableEq, Repr

structure Par where
  task : Task
  size : Nat
  h : Nat
  deriving DecidableEq, Repr

/-- Átomos con su significado previsto. `c = true` es copa; `c = false`, tapa. -/
inductive Atom where
  | tru
  | occupied (i : Nat)
  | count (i k : Nat)
  | countCap (i k : Nat)
  | before (i j : Nat)
  | live (i j : Nat)
  | turn (i j k : Nat)
  | last (i : Nat)
  | incoming (c : Bool) (i j r : Nat)
  | both (a b : Atom)
  | direct (i : Nat)
  | outgoing (i j r : Nat)
  | endsCap (i : Nat)
  | extreme (c : Bool) (j r i : Nat)
  | four (c : Bool) (i j k : Nat)
  | ends (c : Bool) (i k : Nat)
  deriving DecidableEq, Hashable, Repr

abbrev L := Sym.Lit Atom
abbrev E := Sym.Ev Atom
def T : L := pos .tru
def F : L := T.neg
def isF (l : L) : Bool := l == F

/-- Omite las cláusulas con el literal verdadero y quita los literales falsos. -/
def add (c : List L) : List E :=
  if c.contains T then [] else [.clause (c.filter fun l => !isF l)]

/-- Las 20 formas de los puntos bajos, por área y orden lexicográfico, con un 0 final. -/
def lowShapes : List (List Nat) :=
  [[0,0,0,0],[1,0,0,0],[1,1,0,0],[2,0,0,0],[1,1,1,0],[2,1,0,0],[3,0,0,0],[2,1,1,0],
   [2,2,0,0],[3,1,0,0],[2,2,1,0],[3,1,1,0],[3,2,0,0],[2,2,2,0],[3,2,1,0],[3,3,0,0],
   [3,2,2,0],[3,3,1,0],[3,3,2,0],[3,3,3,0]]

section
variable (p : Par)

def late : Bool := p.task == .L
/-- Familia C: todos los puntos de paso. -/
def full : Bool := p.task == .C
/-- Fin del núcleo: bajos 0…19 y altos 20…m-1. -/
def m : Nat := 20 + p.h
def nMark : Nat := if p.task == .M then 4 else if full p then p.h else 0
def pre : Nat := m p + nMark p
def nTail : Nat := if late p then 12 else 4
def N : Nat := pre p + nTail p

def isLow (i : Nat) : Bool := i < 20
def isHigh (i : Nat) : Bool := 20 ≤ i && i < m p
def isCore (i : Nat) : Bool := i < m p
def isMark (i : Nat) : Bool := m p ≤ i && i < pre p
def isTail (i : Nat) : Bool := pre p ≤ i && i < N p

def low : List Nat := List.range 20
def high : List Nat := upto 20 (m p)
def core : List Nat := List.range (m p)
def mark : List Nat := upto (m p) (pre p)
def prefix' : List Nat := List.range (pre p)
def tail : List Nat := upto (pre p) (N p)
def names : List Nat := List.range (N p)

def shape (i : Nat) : List Nat := if isLow i then lowShapes.getD i [] else [3,3,3,3]
def sh (i x : Nat) : Nat := (shape i).getD x 0
def corner (j x : Nat) : Bool := sh j x < sh j (x-1)

/-- Mayor rango del color `c` con que se llega al punto. -/
def maximum (i : Nat) (c : Bool) : Nat :=
  if !isCore p i then (if full p && isMark p i && c then 3 else 4)
  else if c then ((shape i).filter (0 < ·)).length else sh i 0

def active (i : Nat) : L := if isLow i then pos (.occupied i) else T

/-- Etiquetas posibles (rango de copa, rango de tapa) del par i → j. -/
def domain (i j : Nat) : List (Nat × Nat) :=
  let dest := if isCore p j then shape j else if full p && isMark p j then [4,4,4] else [4,4,4,4]
  (dest.zipIdx 1).flatMap fun (height, x) =>
    ((upto 1 (height + 1)).filter fun y =>
      !(isLow i && ((x < 4 && y ≤ sh i (x-1)) || maximum p i true + 1 < x || maximum p i false + 1 < y)) &&
      !(isHigh p i && y == 1) &&
      !(isMark p i && (x < 2 || (!full p && isMark p j && y + m p < i + 1)))).map fun y => (x, y)

/-- i < j: ¿es fijo que i precede a j? -/
def fixed (i j : Nat) : Bool :=
  isTail p j || isMark p i ||
  (isLow j && ((shape i).zip (shape j)).all fun (x, y) => x ≤ y) ||
  (isHigh p j && (isHigh p i || maximum p i false < 2)) ||
  (isMark p j && maximum p i true < 2)

def ord (i j : Nat) : L :=
  if i < j then (if fixed p i j then T else pos (.before i j))
  else (if fixed p j i then F else (pos (.before j i)).neg)

def live (i j : Nat) : L := if isF (ord p i j) then F else pos (.live i j)
def allowed (i j : Nat) : List (Nat × Nat) := if isF (ord p i j) then [] else domain p i j

/-- Umbral r del rango entrante: constante, alias o variable según el dominio. -/
def incAux (c : Bool) (i j : Nat) (ps : List Nat) : Nat → Nat → L
  | 0, _ => F
  | n+1, r =>
    if ps.all (· < r) then F
    else if ps.all (r ≤ ·) then live p i j
    else if !ps.contains r then incAux c i j ps n (r+1)
    else pos (.incoming c i j r)

def coords (c : Bool) (l : List (Nat × Nat)) : List Nat := l.map fun q => if c then q.1 else q.2

def incP (c : Bool) (i j r : Nat) : L := incAux p c i j (coords c (allowed p i j)) (5 - r) r

/-- Umbral r del rango saliente de copa hacia los puntos posteriores (solo L). -/
def outP (i j r : Nat) : L :=
  if r == 1 then live p i j
  else if 5 ≤ r || isF (live p i j) || (r == 4 && isTail p i) || N p < j + r then F
  else pos (.outgoing i j r)

def turn (i j k : Nat) : L := let (a, b, c) := sort3 i j k; pos (.turn a b c)

end

/-! ### Tablas concretas -/

def B : Nat := 64
def incKey (c : Bool) (i j r : Nat) : Nat := (((if c then 1 else 0) * B + i) * B + j) * 8 + r

structure Tabs (p : Par) where
  inc : Memo fun n => incP p (n / 8 / B / B == 1) (n / 8 / B % B) (n / 8 % B) (n % 8)
  liv : Memo fun n => live p (n / B) (n % B)
  alw : Memo fun n => allowed p (n / B) (n % B)

def Tabs.make (p : Par) : Tabs p := ⟨.mk' (2*B*B*8) _, .mk' (B*B) _, .mk' (B*B) _⟩

section
variable {p : Par} (t : Tabs p)

def Tabs.I (c : Bool) (i j r : Nat) : L := t.inc.get (incKey c i j r)
def Tabs.L (i j : Nat) : GenM.L := t.liv.get (i * B + j)
def Tabs.A (i j : Nat) : List (Nat × Nat) := t.alw.get (i * B + j)

def isTriple (i j l : Nat) : Bool := !isF (t.L i j) && !isF (t.L j l) && !isF (t.L i l)
def hasFour (c : Bool) (i j l : Nat) : Bool :=
  isTriple t i j l && !isF (t.I c j l 3) && 2 ≤ maximum p j c
def reachP (c : Bool) (i l : Nat) : Bool :=
  (names p).any fun x => x != i && x != l && hasFour t c i x l

/-- Pares ordenados en el orden de inserción de Python. -/
def pairs (p : Par) : List (Nat × Nat) :=
  (combs 2 (names p)).flatMap fun | [i, j] => [(i, j), (j, i)] | _ => []

def triples : List (Nat × Nat × Nat) :=
  (combs 3 (names p)).flatMap fun g => (perms3 g).filter fun (i, j, l) => isTriple t i j l

/-! ### Cláusulas, por familias y en el orden del generador original -/

def cntBefore (i j : Nat) : L :=
  if j == 0 then T else if j ≤ i then pos (.count (i-1) j) else F

/-- Hay exactamente `q` bajos ocupados. -/
def bCount (q : Nat) : List E :=
  if q == 20 then low.flatMap fun i => add [active i]
  else if q == 0 then low.flatMap fun i => add [(active i).neg]
  else
    let len := min (q+1) 20
    (low.flatMap fun i => (upto 1 (len+1)).flatMap fun j =>
      let y := if j ≤ i+1 then pos (.count i j) else F
      let x := active i
      (if j ≤ i+1 then [Ev.decl (.count i j)] else []) ++
      add [(cntBefore i j).neg, y] ++ add [(cntBefore i (j-1)).neg, x.neg, y] ++
      add [y.neg, cntBefore i j, cntBefore i (j-1)] ++ add [y.neg, cntBefore i j, x]) ++
    add [cntBefore 20 q] ++ (if q < len then add [(cntBefore 20 (q+1)).neg] else [])

def bActive (p : Par) : List E :=
  low.map (fun i => Ev.decl (.occupied i)) ++
  add [active 0] ++ add [active 1] ++ add [active 2, active 3] ++ bCount (p.size - p.h)

def bLive1 (p : Par) (u v : Nat) : List E :=
  let o := ord p u v
  if isF o then [] else
    let g : L := pos (.live u v)
    [Ev.decl (.live u v)] ++ add [g.neg, active u] ++ add [g.neg, active v] ++ add [g.neg, o] ++
    add [(active u).neg, (active v).neg, o.neg, g] ++
    (if (allowed p u v).isEmpty then add [g.neg] else [])

def bLive (p : Par) (i j : Nat) : List E :=
  (if fixed p i j then [] else [Ev.decl (.before i j)]) ++ bLive1 p i j ++ bLive1 p j i

def bTurn (g : List Nat) : List E :=
  (match g with | [i, j, l] => [Ev.decl (.turn i j l)] | _ => []) ++
  (perms3 g).flatMap fun (i, j, l) =>
    if isF (t.L i j) || isF (t.L j l) then []
    else add [(t.L i j).neg, (t.L j l).neg, t.L i l]

def signs3 (g : List Nat) : L := match g with | [i, j, l] => turn i j l | _ => T

/-- Las marcas forman tapa (en C, no hay cuatro en copa ni cuatro altos en tapa); los puntos
finales, copa (tapa en S). -/
def bCups (p : Par) : List E :=
  (if full p then
    ((combs 4 (mark p)).flatMap fun
      | [i, j, k, l] => add [(turn i j k).neg, (turn j k l).neg] | _ => []) ++
    (combs 4 (high p)).flatMap fun
      | [i, j, k, l] => add [turn i j k, turn j k l] | _ => []
   else (combs 3 (mark p)).flatMap fun g => add [(signs3 g).neg]) ++
  (if late p then [] else
    (combs 3 (tail p)).flatMap fun g => add [(signs3 g).col (p.task != .S)])

def bLast (i : Nat) : List E :=
  let z : L := pos (.last i)
  [Ev.decl (.last i)] ++ add [z.neg, active i] ++
  ((mark p).flatMap fun j => add [z.neg, t.L j i]) ++
  ((core p).flatMap fun j => if j != i then add [z.neg, (t.L i j).neg] else []) ++
  (if late p then [] else
    (combs 2 (tail p)).flatMap fun
      | [j, l] => add [z.neg, (turn i j l).col (p.task != .S)] | _ => [])

def bSomeLast (p : Par) : List E := add ((core p).map fun i => pos (.last i))

def isVar (l : L) : List E :=
  match l with | ⟨true, .incoming c i j r⟩ => [Ev.decl (.incoming c i j r)] | _ => []

def bothL (x y : L) : L :=
  if x == T || isF y then y else if y == T || isF x then x else pos (.both x.atom y.atom)
def bothEv (x y : L) : List E :=
  if x == T || isF y || y == T || isF x then [] else
    let z := bothL x y
    [Ev.decl z.atom] ++ add [z.neg, x] ++ add [z.neg, y] ++ add [x.neg, y.neg, z]

def bInc (i j : Nat) : List E :=
  let labels := t.A i j
  ([true, false].flatMap fun c => (upto 1 5).reverse.flatMap fun r =>
    let x := t.I c i j r
    let hi := t.I c i j (r+1)
    (if (coords c labels).contains r then isVar x else []) ++ (if x != hi then add [hi.neg, x] else [])) ++
  (if isF (t.L i j) then [] else
    ((upto 1 5).flatMap fun x =>
      let ys := (labels.filter (·.1 == x)).map (·.2)
      match ys.min?, ys.max? with
      | some lo, some hi =>
        add [(t.I true i j x).neg, t.I true i j (x+1), t.I false i j lo] ++
        add [(t.I true i j x).neg, t.I true i j (x+1), (t.I false i j (hi+1)).neg]
      | _, _ => []) ++
    (if isLow j then [1,2,3].flatMap fun x =>
      if corner j x && labels.contains (x, sh j (x-1))
      then bothEv (t.I true i j x) (t.I false i j (sh j (x-1))) else [] else []))

def bWitness : List E :=
  (low.flatMap fun i => [1,2,3].flatMap fun x =>
    if corner i x then
      add ((active i).neg :: (((names p).filter fun u =>
        u != i && !isF (t.L u i) && (t.A u i).contains (x, sh i (x-1))).map fun u =>
          bothL (t.I true u i x) (t.I false u i (sh i (x-1))))) else []) ++
  ((high p).flatMap fun i => add (((prefix' p).filter fun j =>
    j != i && !(full p && isHigh p j)).map fun j => t.I true j i 4))

/-- `z` equivale a la disyunción de `xs`. -/
def orEv (z : L) (xs : List L) : List E := (xs.flatMap fun x => add [x.neg, z]) ++ add (z.neg :: xs)

def capsInto (i : Nat) : List L := (core p).map fun j => t.I false j i 4

def bDirect : List E :=
  if full p then (mark p).flatMap fun i => add (capsInto t i) else
  ((mark p).flatMap fun i =>
    let z : L := pos (.direct i)
    [Ev.decl (.direct i)] ++ orEv z (capsInto t i) ++ (if p.size == 23 then add [z] else [])) ++
  (if p.size == 22 then (combs 2 (mark p)).flatMap fun
    | [i, j] => add [pos (.direct i), pos (.direct j), t.I false i j 4] | _ => [] else [])

/-! #### Solo para L: puntos posteriores -/

def bOut1 (i j : Nat) : List E :=
  if !isTail p j then [] else
  (upto 2 6).flatMap fun r =>
    let x := outP p i j r
    (match x with | ⟨true, .outgoing i j r⟩ => [Ev.decl (.outgoing i j r)] | _ => []) ++
    add [x.neg, outP p i j (r-1)] ++ add [x.neg, (t.I true i j (6-r)).neg]

def bOut2 (p : Par) (i : Nat) : List E :=
  add ((pos (.last i)).neg :: (tail p).map fun j => outP p i j 4)

def bOut3 (p : Par) (i j : Nat) : List E :=
  if !isTail p j || isF (live p i j) then [] else
  (upto 2 5).flatMap fun r =>
    let x := outP p i j r
    if isF x then [] else
      let ks := (tail p).filter (j < ·)
      (ks.flatMap fun k => bothEv (outP p j k (r-1)) (turn i j k)) ++
      add (x.neg :: ks.map fun k => bothL (outP p j k (r-1)) (turn i j k))

def bEnds (i : Nat) : List E :=
  let y : L := pos (.direct i)
  let z : L := pos (.endsCap i)
  [Ev.decl (.direct i)] ++ orEv y (capsInto t i) ++ [Ev.decl (.endsCap i)] ++
  orEv z (y :: ((tail p).filter (· < i)).map fun j => t.I false j i 4) ++
  ((tail p).filter (i < ·)).flatMap fun j => add [z.neg, t.I true i j 2]

def capBefore (i j : Nat) : L :=
  if j == 0 then T else if j ≤ i then pos (.countCap (i-1) j) else F

/-- Al menos `lo` de los puntos posteriores terminan una cinco-tapa (0 < lo < número). -/
def bCountCap (p : Par) (lo : Nat) : List E :=
  let n := nTail p
  (((tail p).zipIdx).flatMap fun (a, i) => (upto 1 (n+1)).flatMap fun j =>
    let y := if j ≤ i+1 then pos (.countCap i j) else F
    let x : L := pos (.endsCap a)
    (if j ≤ i+1 then [Ev.decl (.countCap i j)] else []) ++
    add [(capBefore i j).neg, y] ++ add [(capBefore i (j-1)).neg, x.neg, y] ++
    add [y.neg, capBefore i j, capBefore i (j-1)] ++ add [y.neg, capBefore i j, x]) ++
  add [capBefore n lo]

def bLate : List (Block Atom) :=
  if !late p then [] else
  ((pairs p).map fun q (_ : Unit) => bOut1 t q.1 q.2) ++
  ((core p).map fun i (_ : Unit) => bOut2 p i) ++
  ((pairs p).map fun q (_ : Unit) => bOut3 p q.1 q.2) ++
  ((tail p).map fun i (_ : Unit) => bEnds t i) ++
  [fun (_ : Unit) => bCountCap p (nTail p + p.size - 25),
   fun (_ : Unit) => (combs (26 - p.size) (tail p)).flatMap fun g =>
    add ((g.map fun i => pos (.direct i)) ++
      (combs 2 g).map fun | [i, j] => t.I false i j 4 | _ => T)]

/-- Solo M y L: con 20 bajos, el último del núcleo no es bajo (Z ≤ 19). En S y C no se usa; de
hecho S con 20 puntos y ningún alto es esa cota. -/
def bFull (p : Par) : List E :=
  if (p.task == .M || p.task == .L) && p.h + 20 == p.size then
    low.flatMap fun i => add [(pos (.last i)).neg] else []

/-- Para cada punto y nivel, un solo predecesor extremo sirve para todos los siguientes. -/
def bExtreme (j : Nat) : List E :=
  [true, false].flatMap fun c => (upto 1 (min 3 (maximum p j c) + 1)).flatMap fun r =>
    let after := (names p).filter fun l => l != j && !isF (t.I c j l (r+1))
    if after.isEmpty then [] else
      let srcs := (if j < pre p then prefix' p else names p).filter fun i =>
        i != j && !isF (t.I c i j r)
      let choices := srcs.map fun i => pos (.extreme c j r i)
      (srcs.flatMap fun i =>
        let q : L := pos (.extreme c j r i)
        [Ev.decl (.extreme c j r i)] ++ add [q.neg, t.I c i j r] ++
        after.flatMap fun l => if i != l && !isF (t.L i l)
          then add [q.neg, (t.I c j l (r+1)).neg, (turn i j l).col c] else []) ++
      (if isLow j || (isHigh p j && c) || (full p && isMark p j && !c) then add ((active j).neg :: choices)
       else after.flatMap fun l => add ((t.I c j l (r+1)).neg :: choices))

def bGrow (i j l : Nat) : List E :=
  ([true, false].flatMap fun c =>
    let s := (turn i j l).col c
    (upto 1 5).flatMap fun r =>
      let x := t.I c i j r
      add [x.neg, (t.L j l).neg, s.neg, t.I c j l (r+1)] ++
      (if 2 ≤ r then add [x.neg, (t.L j l).neg, s.neg, t.I c i l r] ++
        add [(t.I c i l r).neg, (t.L i j).neg, (t.L j l).neg, s, x] else [])) ++
  (if late p && isTail p j then
    (upto 1 4).flatMap fun r =>
      add [(outP p j l r).neg, (t.L i j).neg, (turn i j l).neg, outP p i j (r+1)] else [])

def bPaths (i j l : Nat) : List E :=
  [true, false].flatMap fun c =>
    if isF (t.I c j l 3) || maximum p j c < 2 then [] else
      let u : L := pos (.four c i j l)
      [Ev.decl (.four c i j l)] ++ add [u.neg, t.L i j] ++ add [u.neg, t.I c j l 3] ++
      add [u.neg, (turn i j l).col c] ++ [Ev.decl (.ends c i l)] ++ add [u.neg, pos (.ends c i l)]

def bPacket (reach : Bool → Nat → Nat → Bool) (i j k l : Nat) : List E :=
  let a := (t.L i j).neg; let b := (t.L j k).neg; let d := (t.L k l).neg
  let u := turn i j k; let v := turn i j l; let w := turn i k l; let x := turn j k l
  add [a, b, d, u.neg, v, x.neg] ++ add [a, b, d, u, v.neg, x] ++
  add [a, b, d, v.neg, w, x.neg] ++ add [a, b, d, v, w.neg, x] ++
  [true, false].flatMap fun c =>
    (if hasFour t c i k l && !isF (t.I c j k 2)
      then add [a, b, d, (u.col c).neg, (x.col c).neg, pos (.four c i k l)] else []) ++
    (if !isF (t.I c k l 4) && hasFour t c i j k && reach (!c) i l
      then add [(pos (.four c i j k)).neg, d, (x.col c).neg, (pos (.ends (!c) i l)).neg] else [])

end

/-- La fórmula completa, en bloques y en orden. -/
def blocks (p : Par) : List (Block Atom) :=
  let t := Tabs.make p
  let ps := pairs p
  let ts := triples t
  let rc : Memo (fun n => reachP t (n / B / B == 1) (n / B % B) (n % B)) := .mk' (2*B*B) _
  let reach := fun (c : Bool) i l => rc.get (((if c then 1 else 0) * B + i) * B + l)
  [fun (_ : Unit) => [.decl .tru, .clause [T]], fun (_ : Unit) => bActive p] ++
  ((combs 2 (names p)).map fun g (_ : Unit) => match g with | [i, j] => bLive p i j | _ => []) ++
  ((combs 3 (names p)).map fun g (_ : Unit) => bTurn t g) ++
  [fun (_ : Unit) => bCups p] ++ ((core p).map fun i (_ : Unit) => bLast t i) ++
  [fun (_ : Unit) => bSomeLast p] ++
  (ps.map fun q (_ : Unit) => bInc t q.1 q.2) ++
  [fun (_ : Unit) => bWitness t, fun (_ : Unit) => bDirect t] ++ bLate t ++
  [fun (_ : Unit) => bFull p] ++ ((names p).map fun j (_ : Unit) => bExtreme t j) ++
  (ts.map fun q (_ : Unit) => bGrow t q.1 q.2.1 q.2.2) ++
  (ts.map fun q (_ : Unit) => bPaths t q.1 q.2.1 q.2.2) ++
  ((combs 4 (names p)).map fun g (_ : Unit) =>
    (orders (fun i j => !isF (ord p i j)) 4 g).flatMap fun
      | [i, j, k, l] => bPacket t reach i j k l | _ => [])

end GenM

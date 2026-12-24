import Std.Data.HashMap
/-!
Generador en Lean de las fórmulas G(k, h) (SAT.md, 10.1). No usa Mathlib.

`blocks k h` da, en orden, las declaraciones de variables y las cláusulas de la
fórmula. Las variables son átomos simbólicos (`Atom`), no números: el enlace con
las configuraciones geométricas se hace dando un valor a cada átomo.
`exportG` numera los átomos por orden de declaración y escribe el fichero CNF.

Es una traducción de `contacts('F', 23-k, h)` de Ali Uyar (r2_rejected.py,
commit 446dcfe6, licencia MIT) con el bloque de rechazados posteriores ampliado
a k puntos, como en r24/uno_r24.py.
-/
namespace GenG

/-- Átomos con su significado previsto. `c = true` es copa; `c = false`, tapa. -/
inductive Atom where
  | tru
  | occupied (i : Nat)
  | count (i k : Nat)
  | before (i j : Nat)
  | live (i j : Nat)
  | turn (i j k : Nat)
  | last (i : Nat)
  | incoming (c : Bool) (i j r : Nat)
  | extended (i j r : Nat)
  | both (a b : Atom)
  | pivot (c : Bool) (j r i : Nat)
  | down (j r k : Nat)
  | four (c : Bool) (i j k : Nat)
  | ends (c : Bool) (i k : Nat)
  | five (i j k : Nat)
  | six (i k : Nat)
  deriving DecidableEq, Hashable, Repr

structure Lit where
  sign : Bool
  atom : Atom
  deriving DecidableEq, Repr

instance : Inhabited Lit := ⟨⟨true, .tru⟩⟩

def pos (a : Atom) : Lit := ⟨true, a⟩
def T : Lit := pos .tru
def Lit.neg (l : Lit) : Lit := ⟨!l.sign, l.atom⟩
def F : Lit := T.neg
def Lit.isF (l : Lit) : Bool := l == F
/-- `l` si el color es copa y su negación si es tapa. -/
def Lit.col (l : Lit) (c : Bool) : Lit := if c then l else l.neg

abbrev Clause := List Lit

inductive Ev where
  | decl (a : Atom)
  | clause (c : Clause)

/-- Omite las cláusulas con el literal verdadero y quita los literales falsos. -/
def add (c : Clause) : List Ev :=
  if c.contains T then [] else [.clause (c.filter fun l => !l.isF)]

/-! ### Tablas: solo aceleran la evaluación; `Memo.get_eq` dice que no cambian nada. -/

structure Memo {α : Type} (f : Nat → α) where
  arr : Array α
  ok : ∀ i (h : i < arr.size), arr[i] = f i

def Memo.mk' {α : Type} (n : Nat) (f : Nat → α) : Memo f :=
  ⟨Array.ofFn (fun i : Fin n => f i), by intro i h; simp⟩

def Memo.get {α : Type} {f : Nat → α} (m : Memo f) (i : Nat) : α :=
  if h : i < m.arr.size then m.arr[i] else f i

theorem Memo.get_eq {α : Type} {f : Nat → α} (m : Memo f) (i : Nat) : m.get i = f i := by
  unfold Memo.get; split
  · exact m.ok i _
  · rfl

/-! ### Combinaciones en el orden de Python -/

def combs {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: l => (combs n l).map (a :: ·) ++ combs (n+1) l

def upto (a b : Nat) : List Nat := (List.range (b - a)).map (a + ·)

/-! ### Nombres de los puntos -/

/-- Las 20 formas de los puntos bajos, por área y orden lexicográfico, con un 0 final. -/
def lowShapes : List (List Nat) :=
  [[0,0,0,0],[1,0,0,0],[1,1,0,0],[2,0,0,0],[1,1,1,0],[2,1,0,0],[3,0,0,0],[2,1,1,0],
   [2,2,0,0],[3,1,0,0],[2,2,1,0],[3,1,1,0],[3,2,0,0],[2,2,2,0],[3,2,1,0],[3,3,0,0],
   [3,2,2,0],[3,3,1,0],[3,3,2,0],[3,3,3,0]]

section
variable (k h : Nat)

def isLow (i : Nat) : Bool := i < 20
def isHigh (i : Nat) : Bool := 20 ≤ i && i < 20 + h
def isCore (i : Nat) : Bool := i < 20 + h
def leftS : Nat := 20 + h
def isLeft (i : Nat) : Bool := leftS h ≤ i && i < leftS h + 5
/-- El primer extremo. -/
def e : Nat := 25 + h
/-- El último rechazado (es `e` si k = 0). -/
def b : Nat := e h + k
def rightS : Nat := b k h + 1
def isRight (i : Nat) : Bool := rightS k h ≤ i && i < rightS k h + 5
def N : Nat := rightS k h + 5
def isRej (i : Nat) : Bool := isCore h i || (e h ≤ i && i ≤ b k h)
def names : List Nat := List.range (N k h)
def core : List Nat := List.range (20 + h)
def low : List Nat := List.range 20
def high : List Nat := upto 20 (20 + h)
def left : List Nat := upto (leftS h) (leftS h + 5)
def right : List Nat := upto (rightS k h) (rightS k h + 5)
def tail : List Nat := upto (e h + 1) (b k h + 1)

def shape (i : Nat) : List Nat := if isLow i then lowShapes.getD i [] else [3,3,3,3]
def sh (i x : Nat) : Nat := (shape i).getD x 0

def extent (i : Nat) (c : Bool) : Nat :=
  if i == e h then (if c then 5 else 3)
  else if !isCore h i then (if c then 5 else 4)
  else if c then ((shape i).filter (0 < ·)).length else sh i 0

def present (i : Nat) : Lit := if isLow i then pos (.occupied i) else T

/-- Etiquetas posibles (rango de copa, rango de tapa) de la arista i → j. -/
def domain (i j : Nat) : List (Nat × Nat) :=
  let dest := if isCore h j then shape j else if j == e h then [3,3,3,3,3] else [4,4,4,4,4]
  (dest.zipIdx 1).flatMap fun (height, x) =>
    ((upto 1 (height + 1)).filter fun y =>
      !(isHigh h i && isCore h j && y == 1) &&
      !(isLow i && ((x ≤ 4 && y ≤ sh i (x-1)) || extent h i true + 1 < x || extent h i false + 1 < y)) &&
      !(i == e h && y == 1) &&
      !(isLeft h i && isLeft h j && !(i + 2 ≤ x + leftS h && x + leftS h ≤ j + 1)) &&
      !(isRight k h i && isRight k h j && !(i + 2 ≤ x + rightS k h && x + rightS k h ≤ j + 1)) &&
      !(i == b k h && j + 1 < x + rightS k h)).map fun y => (x, y)

/-- i < j: ¿es fijo que i precede a j? -/
def fixed (i j : Nat) : Bool :=
  !isCore h j ||
  (isLow j && ((shape i).zip (shape j)).all fun (x, y) => x ≤ y) ||
  (isHigh h j && (isHigh h i || extent h i false ≤ 1))

def ord (i j : Nat) : Lit :=
  if i < j then (if fixed h i j then T else pos (.before i j))
  else (if fixed h j i then F else (pos (.before j i)).neg)

def live (i j : Nat) : Lit := if (ord h i j).isF then F else pos (.live i j)
def allowed (i j : Nat) : List (Nat × Nat) := if (ord h i j).isF then [] else domain k h i j

/-- Umbral r del rango entrante: constante, alias o variable según el dominio. -/
def incAux (c : Bool) (i j : Nat) (ps : List Nat) : Nat → Nat → Lit
  | 0, _ => F
  | n+1, r =>
    if ps.all (· < r) then F
    else if ps.all (r ≤ ·) then live h i j
    else if !ps.contains r then incAux c i j ps n (r+1)
    else pos (.incoming c i j r)

def coords (c : Bool) (l : List (Nat × Nat)) : List Nat := l.map fun p => if c then p.1 else p.2
def lim (c : Bool) : Nat := if c then 6 else 5

def incP (c : Bool) (i j r : Nat) : Lit :=
  incAux h c i j (coords c (allowed k h i j)) (lim c - r) r

def outP (i j r : Nat) : Lit :=
  let limit := if i == e h then 2 else if isHigh h i && isRej k h j then 3 else 4
  if r == 1 then live h i j
  else if limit < r || (live h i j).isF || N k h < j + r then F
  else if isRej k h j && r == 2 then live h i j
  else pos (.extended i j r)

def sort3 (i j k : Nat) : Nat × Nat × Nat :=
  let (a, b) := if i < j then (i, j) else (j, i)
  if k < a then (k, a, b) else if k < b then (a, k, b) else (a, b, k)
def turn (i j k : Nat) : Lit := let (a, b, c) := sort3 i j k; pos (.turn a b c)

end

/-! ### Tablas concretas -/

def M : Nat := 64
def incKey (c : Bool) (i j r : Nat) : Nat := (((if c then 1 else 0) * M + i) * M + j) * 8 + r
def pairKey (i j r : Nat) : Nat := (i * M + j) * 8 + r

structure Tabs (k h : Nat) where
  inc : Memo fun n => incP k h (n / 8 / M / M == 1) (n / 8 / M % M) (n / 8 % M) (n % 8)
  out : Memo fun n => outP k h (n / 8 / M) (n / 8 % M) (n % 8)
  liv : Memo fun n => live h (n / M) (n % M)
  alw : Memo fun n => allowed k h (n / M) (n % M)

def Tabs.make (k h : Nat) : Tabs k h :=
  ⟨.mk' (2*M*M*8) _, .mk' (M*M*8) _, .mk' (M*M) _, .mk' (M*M) _⟩

section
variable {k h : Nat} (t : Tabs k h)

def Tabs.I (c : Bool) (i j r : Nat) : Lit := t.inc.get (incKey c i j r)
def Tabs.O (i j r : Nat) : Lit := t.out.get (pairKey i j r)
def Tabs.L (i j : Nat) : Lit := t.liv.get (i * M + j)
def Tabs.A (i j : Nat) : List (Nat × Nat) := t.alw.get (i * M + j)

def isTriple (i j l : Nat) : Bool := !(t.L i j).isF && !(t.L j l).isF && !(t.L i l).isF
def hasFour (c : Bool) (i j l : Nat) : Bool :=
  isTriple t i j l && !(t.I c j l 3).isF && 2 ≤ extent h j c
def hasFive (i j l : Nat) : Bool := isTriple t i j l && !(t.I true j l 4).isF
def reachP (c : Bool) (i l : Nat) : Bool :=
  (names k h).any fun m => m != i && m != l && hasFour t c i m l
def sixP (i l : Nat) : Bool :=
  !isCore h l && (names k h).any fun m => m != i && m != l && isTriple t i m l

/-- Ordenaciones de una lista compatibles con los órdenes fijos. -/
def orders (ok : Nat → Nat → Bool) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [a] => [[a]]
  | n+1, l => l.flatMap fun i =>
      let rest := l.filter (· != i)
      if rest.all (ok i) then (orders ok n rest).map (i :: ·) else []

def perms3 : List Nat → List (Nat × Nat × Nat)
  | [a, b, c] => [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
  | _ => []

/-- Pares ordenados en el orden de inserción de Python. -/
def pairs (k h : Nat) : List (Nat × Nat) :=
  (combs 2 (names k h)).flatMap fun | [i, j] => [(i, j), (j, i)] | _ => []

def triples : List (Nat × Nat × Nat) :=
  (combs 3 (names k h)).flatMap fun g => (perms3 g).filter fun (i, j, l) => isTriple t i j l

abbrev Block := Unit → List Ev

/-! ### Cláusulas, por familias y en el orden del generador original -/

def cntBefore (i j : Nat) : Lit :=
  if j == 0 then T else if j ≤ i then pos (.count (i-1) j) else F

def bCount (m : Nat) : List Ev :=
  if m == 20 then low.flatMap fun i => add [present i]
  else
    let len := min (m+1) 20
    (low.flatMap fun i => (upto 1 (len+1)).flatMap fun j =>
      let y := if j ≤ i+1 then pos (.count i j) else F
      let x := present i
      (if j ≤ i+1 then [Ev.decl (.count i j)] else []) ++
      add [(cntBefore i j).neg, y] ++ add [(cntBefore i (j-1)).neg, x.neg, y] ++
      add [y.neg, cntBefore i j, cntBefore i (j-1)] ++ add [y.neg, cntBefore i j, x]) ++
    add [cntBefore 20 m] ++ (if m < len then add [(cntBefore 20 (m+1)).neg] else [])

def bPresent (k h : Nat) : List Ev :=
  low.map (fun i => Ev.decl (.occupied i)) ++
  add [present 0] ++ add [present 1] ++ add [present 2, present 3] ++ bCount (23 - k - h)

def bLive1 (k h u v : Nat) : List Ev :=
  let o := ord h u v
  if o.isF then [] else
    let g := pos (.live u v)
    [Ev.decl (.live u v)] ++ add [g.neg, present u] ++ add [g.neg, present v] ++ add [g.neg, o] ++
    add [(present u).neg, (present v).neg, o.neg, g] ++
    (if (allowed k h u v).isEmpty then add [g.neg] else [])

def bLive (k h i j : Nat) : List Ev :=
  (if fixed h i j then [] else [Ev.decl (.before i j)]) ++ bLive1 k h i j ++ bLive1 k h j i

def bTurn (g : List Nat) : List Ev :=
  (match g with | [i, j, l] => [Ev.decl (.turn i j l)] | _ => []) ++
  (perms3 g).flatMap fun (i, j, l) =>
    if (t.L i j).isF || (t.L j l).isF then []
    else add [(t.L i j).neg, (t.L j l).neg, t.L i l]

def signs3 (g : List Nat) : Lit := match g with | [i, j, l] => turn i j l | _ => T

def bCups (k h : Nat) : List Ev :=
  (combs 3 (left h)).flatMap (fun g => add [signs3 g]) ++
  (combs 3 (b k h :: right k h)).flatMap (fun g => add [signs3 g])

def bLast (i : Nat) : List Ev :=
  let z := pos (.last i)
  [Ev.decl (.last i)] ++ add [z.neg, present i] ++
  ((core h).flatMap fun j => if i != j then add [z.neg, (t.L i j).neg] else []) ++
  ((combs 2 (left h)).flatMap fun | [j, l] => add [z.neg, turn i j l] | _ => []) ++
  (tail k h ++ right k h).flatMap fun j => add [z.neg, (turn i (e h) j).neg]

def bKept (k h : Nat) : List Ev :=
  add ((core h).map fun i => pos (.last i)) ++
  (combs 6 (left h ++ right k h)).flatMap fun g =>
    add ((List.range 4).map fun s => (signs3 ((g.drop s).take 3)).neg)

def isVar (l : Lit) : List Ev :=
  match l with | ⟨true, .incoming c i j r⟩ => [Ev.decl (.incoming c i j r)] | _ => []

def bothL (x y : Lit) : Lit :=
  if x == T || y.isF then y else if y == T || x.isF then x else pos (.both x.atom y.atom)
def bothEv (x y : Lit) : List Ev :=
  if x == T || y.isF || y == T || x.isF then [] else
    let z := bothL x y
    [Ev.decl z.atom] ++ add [z.neg, x] ++ add [z.neg, y] ++ add [x.neg, y.neg, z]

def corner (j x : Nat) : Bool := sh j x < sh j (x-1)

def bInc (i j : Nat) : List Ev :=
  let labels := t.A i j
  ([true, false].flatMap fun c => (upto 1 (lim c)).reverse.flatMap fun r =>
    let x := t.I c i j r
    let hi := t.I c i j (r+1)
    (if (coords c labels).contains r then isVar x else []) ++ (if x != hi then add [hi.neg, x] else [])) ++
  (if (t.L i j).isF then [] else
    ((upto 1 6).flatMap fun x =>
      let ys := (labels.filter (·.1 == x)).map (·.2)
      match ys.min?, ys.max? with
      | some lo, some hi =>
        add [(t.I true i j x).neg, t.I true i j (x+1), t.I false i j lo] ++
        add [(t.I true i j x).neg, t.I true i j (x+1), (t.I false i j (hi+1)).neg]
      | _, _ => []) ++
    (if isLow j then [1,2,3].flatMap fun x =>
      if corner j x && labels.contains (x, sh j (x-1))
      then bothEv (t.I true i j x) (t.I false i j (sh j (x-1))) else [] else []))

def bWitness : List Ev :=
  ((high h).flatMap fun i => add (((core h).filter (· != i)).map fun j => t.I true j i 4)) ++
  (low.flatMap fun i => [1,2,3].flatMap fun x =>
    if corner i x then
      add ((present i).neg :: (((names k h).filter fun u =>
        u != i && !(t.L u i).isF && (t.A u i).contains (x, sh i (x-1))).map fun u =>
          bothL (t.I true u i x) (t.I false u i (sh i (x-1))))) else []) ++
  add ((((names k h).filter fun j => isRej k h j && j != e h)).map fun j => t.I true j (e h) 5) ++
  ((core h).flatMap fun i => ((left h).zipIdx 2).flatMap fun (j, r) =>
    add [(pos (.last i)).neg, (t.I true i j r).neg])

def bOut (i j : Nat) : List Ev :=
  (upto 2 6).flatMap fun r =>
    let x := t.O i j r
    (match x with | ⟨true, .extended i j r⟩ => [Ev.decl (.extended i j r)] | _ => []) ++
    add [x.neg, t.O i j (r-1)] ++ add [x.neg, (t.I false i j (6-r)).neg]

def bPivot (j : Nat) : List Ev :=
  ([true, false].flatMap fun c => (upto 1 (min (lim c - 2) (extent h j c) + 1)).flatMap fun r =>
    let after := (names k h).filter fun l => j != l && !(t.I c j l (r+1)).isF
    if after.isEmpty then [] else
      let srcs := (if isCore h j then core h else names k h).filter fun i =>
        i != j && !(t.I c i j r).isF
      let choices := srcs.map fun i => pos (.pivot c j r i)
      (srcs.flatMap fun i =>
        let p := pos (.pivot c j r i)
        [Ev.decl (.pivot c j r i)] ++ add [p.neg, t.I c i j r] ++
        after.flatMap fun l => if l != i && !(t.L i l).isF
          then add [p.neg, (t.I c j l (r+1)).neg, (turn i j l).col c] else []) ++
      (if isLow j || ((j == e h || isHigh h j) && c) then add ((present j).neg :: choices)
       else after.flatMap fun l => add ((t.I c j l (r+1)).neg :: choices))) ++
  (upto 1 4).flatMap fun r =>
    let before := (names k h).filter fun i =>
      i != j && !(t.O i j (r+1)).isF && (2 ≤ r || !isRej k h j)
    if before.isEmpty then [] else
      let dsts := (names k h).filter fun l => j != l && !(t.O j l r).isF
      let choices := dsts.map fun l => pos (.down j r l)
      (dsts.flatMap fun l =>
        let p := pos (.down j r l)
        [Ev.decl (.down j r l)] ++ add [p.neg, t.O j l r] ++
        before.flatMap fun i => if l != i && !(t.L i l).isF
          then add [p.neg, (t.O i j (r+1)).neg, (turn i j l).neg] else []) ++
      before.flatMap fun i => add ((t.O i j (r+1)).neg :: choices)

def bGrow (i j l : Nat) : List Ev :=
  ([true, false].flatMap fun c =>
    let s := (turn i j l).col c
    (upto 1 (lim c)).flatMap fun r =>
      let x := t.I c i j r
      add [x.neg, (t.L j l).neg, s.neg, t.I c j l (r+1)] ++
      (if 2 ≤ r then add [x.neg, (t.L j l).neg, s.neg, t.I c i l r] ++
        add [(t.I c i l r).neg, (t.L i j).neg, (t.L j l).neg, s, x] else [])) ++
  ((upto 1 5).flatMap fun r => add [(t.O j l r).neg, (t.L i j).neg, turn i j l, t.O i j (r+1)]) ++
  (if j == e h && isCore h i then add [(t.I true i j 5).neg, (turn i j l).neg] else [])

def bFull (k h : Nat) : List Ev :=
  if h + 20 == 23 - k then low.flatMap fun i => add [(pos (.last i)).neg] else []

def bPaths (i j l : Nat) : List Ev :=
  ([true, false].flatMap fun c =>
    if (t.I c j l 3).isF || extent h j c < 2 then [] else
      let u := pos (.four c i j l)
      [Ev.decl (.four c i j l)] ++ add [u.neg, t.L i j] ++ add [u.neg, t.I c j l 3] ++
      add [u.neg, (turn i j l).col c] ++ [Ev.decl (.ends c i l)] ++ add [u.neg, pos (.ends c i l)]) ++
  (if (t.I true j l 4).isF then [] else
    let u := pos (.five i j l)
    [Ev.decl (.five i j l)] ++ add [u.neg, t.L i j] ++ add [u.neg, t.I true j l 4] ++
    add [u.neg, turn i j l]) ++
  (if isCore h l then [] else
    let v := pos (.six i l)
    [Ev.decl (.six i l)] ++ add [v.neg, t.L i l] ++ add [v.neg, (t.L i j).neg, (t.L j l).neg, turn i j l])

def bPacket (reach : Bool → Nat → Nat → Bool) (six : Nat → Nat → Bool) (i j l m : Nat) : List Ev :=
  let g := (t.L i j).neg; let hh := (t.L j l).neg; let d := (t.L l m).neg
  let u := turn i j l; let v := turn i j m; let w := turn i l m; let x := turn j l m
  add [g, hh, d, u.neg, v, x.neg] ++ add [g, hh, d, u, v.neg, x] ++
  add [g, hh, d, v.neg, w, x.neg] ++ add [g, hh, d, v, w.neg, x] ++
  ([true, false].flatMap fun c =>
    (if hasFour t c i l m && !(t.I c j l 2).isF
      then add [g, hh, d, (u.col c).neg, (x.col c).neg, pos (.four c i l m)] else []) ++
    (if !(t.I c l m 4).isF && hasFour t c i j l && reach (!c) i m
      then add [(pos (.four c i j l)).neg, d, (x.col c).neg, (pos (.ends (!c) i m)).neg] else [])) ++
  (if hasFive t i l m && hasFour t true i j l
    then add [(pos (.four true i j l)).neg, d, x.neg, pos (.five i l m)] else []) ++
  (if hasFive t i j l && six i m && !(t.I true l m 5).isF
    then add [(pos (.five i j l)).neg, d, x.neg, pos (.six i m)] else [])

end

/-- La fórmula G(k, h) completa, en bloques y en orden. -/
def blocks (k h : Nat) : List Block :=
  let t := Tabs.make k h
  let ps := pairs k h
  let ts := triples t
  let rc : Memo (fun n => reachP t (n / M / M == 1) (n / M % M) (n % M)) := .mk' (2*M*M) _
  let sx : Memo (fun n => sixP t (n / M) (n % M)) := .mk' (M*M) _
  let reach := fun (c : Bool) i l => rc.get (((if c then 1 else 0) * M + i) * M + l)
  let six := fun i l => sx.get (i * M + l)
  [fun (_ : Unit) => [.decl .tru, .clause [T]], fun (_ : Unit) => bPresent k h] ++
  ((combs 2 (names k h)).map fun g (_ : Unit) => match g with | [i, j] => bLive k h i j | _ => []) ++
  ((combs 3 (names k h)).map fun g (_ : Unit) => bTurn t g) ++
  [fun (_ : Unit) => bCups k h] ++ ((core h).map fun i (_ : Unit) => bLast t i) ++ [fun (_ : Unit) => bKept k h] ++
  (ps.map fun p (_ : Unit) => bInc t p.1 p.2) ++ [fun (_ : Unit) => bWitness t] ++
  (ps.map fun p (_ : Unit) => bOut t p.1 p.2) ++ ((names k h).map fun j (_ : Unit) => bPivot t j) ++
  (ts.map fun p (_ : Unit) => bGrow t p.1 p.2.1 p.2.2) ++ [fun (_ : Unit) => bFull k h] ++
  (ts.map fun p (_ : Unit) => bPaths t p.1 p.2.1 p.2.2) ++
  ((combs 4 (names k h)).map fun g (_ : Unit) =>
    (orders (fun i j => !(ord h i j).isF) 4 g).flatMap fun
      | [i, j, l, m] => bPacket t reach six i j l m | _ => [])

/-- Las cláusulas de G(k, h). El enlace geométrico debe probar que todas se cumplen. -/
def clauses (k h : Nat) : List Clause :=
  (blocks k h).flatMap fun f => (f ()).filterMap fun | .clause c => some c | .decl _ => none

/-- La cláusula se cumple con la valoración `v`. -/
def Holds (v : Atom → Prop) (c : Clause) : Prop :=
  ∃ l ∈ c, if l.sign then v l.atom else ¬ v l.atom

/-- `v` cumple la fórmula entera. Es el `input` que espera `refutationsG_of_inputs`,
con átomos en lugar de números. -/
def Input (k h : Nat) (v : Atom → Prop) : Prop := ∀ c ∈ clauses k h, Holds v c

/-- Lo que comprueba `cake_lpr` sobre el fichero que escribe `exportG`. Aquí es solo
una definición: no se afirma ni se toma como axioma. -/
def Unsat (k h : Nat) : Prop := ∀ v, ¬ Input k h v

/-- Escribe el cuerpo del CNF y devuelve (variables, cláusulas). -/
def exportG (k h : Nat) (path : System.FilePath) : IO (Nat × Nat) := do
  let out ← IO.FS.Handle.mk path .write
  let mut num : Std.HashMap Atom Nat := {}
  let mut nc := 0
  let mut buf := ""
  for f in blocks k h do
    for ev in f () do
      match ev with
      | .decl a => if !num.contains a then num := num.insert a (num.size + 1)
      | .clause c =>
        nc := nc + 1
        for l in c do
          match num[l.atom]? with
          | some n => buf := buf ++ (if l.sign then "" else "-") ++ toString n ++ " "
          | none => throw (IO.userError s!"átomo sin declarar: {repr l.atom}")
        buf := buf ++ "0\n"
    if buf.utf8ByteSize > 1000000 then
      out.putStr buf; buf := ""
  out.putStr buf
  return (num.size, nc)

end GenG

def main (args : List String) : IO Unit := do
  match args with
  | [k, h, path] =>
    let (nv, nc) ← GenG.exportG k.toNat! h.toNat! path
    IO.println s!"{nv} {nc}"
  | _ => throw (IO.userError "uso: geng K H FICHERO")

import Sym
/-!
Generador en Lean de las fórmulas de `../k45/flex.py` (camino a 69). Sigue a `../genM/GenM.lean`
(familia C) con las opciones que usa el camino a 69:

* `h` altos en un núcleo de 23 puntos (los otros 23 - h son bajos);
* `q` marcas P (terminan una tapa desde el núcleo y empiezan otra) y `vm` marcas genéricas (solo
  terminan una tapa desde el núcleo);
* `post` puntos posteriores (terminan una tapa desde el núcleo, también sin cada punto del núcleo,
  y empiezan otra), cuatro puntos de cola y `cola2` puntos de la cola de tapa del último posterior;
* `mezcla`: la cola de copa del último del núcleo son cuatro puntos elegidos entre los posteriores,
  los cuatro de cola (opcionales) y la cola del último posterior;
* `primero`: la primera marca va antes que los altos, que las demás marcas y que las genéricas;
* `libres`: no se exige que los altos terminen una copa;
* `size` puntos en el núcleo (23) y `cola` puntos de cola (4);
* `nada`: bloques AB. La cola no es la copa del último del núcleo, sino `cola` puntos en orden
  cronológico sin cinco-copa ni cinco-tapa (puntos que no empiezan ninguna cinco-cadena);
* `antes`: las primeras `antes` marcas van antes que todos los altos.

Valores fijos de flex.py: no4 = dos = True, todas = False y el resto de
opciones apagadas. `blocks p` da las declaraciones y cláusulas en el mismo orden que flex.py;
`comparar_f.py` contrasta las huellas. Sin Mathlib.

flex.py parte de `balance` de Ali Uyar (r2_balance.py, commit 446dcfe6, licencia MIT).
-/
namespace GenF
open Sym

structure Par where
  h : Nat
  q : Nat
  vm : Nat := 0
  post : Nat := 0
  cola2 : Nat := 0
  mezcla : Bool := false
  primero : Bool := false
  libres : Bool := false
  size : Nat := 23
  cola : Nat := 4
  nada : Bool := false
  antes : Nat := 0
  deriving DecidableEq, Repr

/-- Átomos con su significado previsto. `c = true` es copa; `c = false`, tapa. -/
inductive Atom where
  | tru
  | occupied (i : Nat)
  | count (i k : Nat)
  | countSel (i k : Nat)
  | before (i j : Nat)
  | live (i j : Nat)
  | turn (i j k : Nat)
  | sel (i : Nat)
  | last (i : Nat)
  | incoming (c : Bool) (i j r : Nat)
  | both (a b : Atom)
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

/-- Fin del núcleo: bajos 0…19 y altos 20…m-1. Después, marcas, genéricas, posteriores, cola y cola2. -/
def m : Nat := 20 + p.h
def vk0 : Nat := m p + p.q
def pre : Nat := vk0 p + p.vm
def tl0 : Nat := pre p + p.post
def t20 : Nat := tl0 p + p.cola
def N : Nat := t20 p + p.cola2

def isLow (i : Nat) : Bool := i < 20
def isHigh (i : Nat) : Bool := 20 ≤ i && i < m p
def isCore (i : Nat) : Bool := i < m p
def isMark (i : Nat) : Bool := m p ≤ i && i < vk0 p
def isVmk (i : Nat) : Bool := vk0 p ≤ i && i < pre p
def isPos (i : Nat) : Bool := pre p ≤ i && i < tl0 p
def isTail (i : Nat) : Bool := tl0 p ≤ i && i < t20 p
def isTail2 (i : Nat) : Bool := t20 p ≤ i && i < N p

def low : List Nat := List.range 20
def high : List Nat := upto 20 (m p)
def core : List Nat := List.range (m p)
def mark : List Nat := upto (m p) (vk0 p)
def vmk : List Nat := upto (vk0 p) (pre p)
def prefix' : List Nat := List.range (pre p)
def posL : List Nat := upto (pre p) (tl0 p)
def tail : List Nat := upto (tl0 p) (t20 p)
def tail2 : List Nat := upto (t20 p) (N p)
def names : List Nat := List.range (N p)
/-- Candidatos a la cola del último del núcleo con `mezcla`. -/
def after : List Nat := posL p ++ tail p ++ tail2 p

def shape (i : Nat) : List Nat := if isLow i then lowShapes.getD i [] else [3,3,3,3]
def sh (i x : Nat) : Nat := (shape i).getD x 0
def corner (j x : Nat) : Bool := sh j x < sh j (x-1)

/-- Mayor rango del color `c` con que se llega al punto. -/
def maximum (i : Nat) (c : Bool) : Nat :=
  if !isCore p i then (if (isMark p i || isPos p i) && c then 3 else 4)
  else if c then ((shape i).filter (0 < ·)).length else sh i 0

def active (i : Nat) : L := if isLow i || (p.mezcla && isTail p i) then pos (.occupied i) else T

/-- Con `mezcla`, el punto entra en la cola del último del núcleo. -/
def selL (x : Nat) : L := if isTail p x then active p x else pos (.sel x)

/-- Etiquetas posibles (rango de copa, rango de tapa) del par i → j. -/
def domain (i j : Nat) : List (Nat × Nat) :=
  let dest := if isCore p j then shape j else if isMark p j || isPos p j then [4,4,4] else [4,4,4,4]
  (dest.zipIdx 1).flatMap fun (height, x) =>
    ((upto 1 (height + 1)).filter fun y =>
      !(isLow i && ((x < 4 && y ≤ sh i (x-1)) || maximum p i true + 1 < x || maximum p i false + 1 < y)) &&
      !(isHigh p i && y == 1 && !p.libres) &&
      !((isMark p i || isPos p i || isVmk p i) && x < 2)).map fun y => (x, y)

/-- i < j: ¿es fijo que i precede a j? -/
def fixed (i j : Nat) : Bool :=
  if (isPos p i && isTail p j) || (isTail p i && isTail2 p j) then false
  else if isMark p i && isVmk p j then false
  else
    isTail p j || isPos p j || isTail2 p j || isMark p i ||
    (isLow j && ((shape i).zip (shape j)).all fun (x, y) => x ≤ y) ||
    (isHigh p j && (isHigh p i || maximum p i false < 2)) ||
    isVmk p i || ((isMark p j || isVmk p j) && maximum p i true < 2)

/-- i es un alto y j, una de las marcas que van antes que todos los altos. -/
def rev (i j : Nat) : Bool := isHigh p i && isMark p j && j < m p + p.antes

def ord (i j : Nat) : L :=
  if i < j then (if rev p i j then F else if fixed p i j then T else pos (.before i j))
  else (if rev p j i then T else if fixed p j i then F else (pos (.before j i)).neg)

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
def Tabs.L (i j : Nat) : GenF.L := t.liv.get (i * B + j)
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

/-! ### Cláusulas, por familias y en el orden de flex.py -/

/-- Contador unario de `count_range` (r2_sources.py) antes del elemento `i`. -/
def cntPrev (mk : Nat → Nat → Atom) (i j : Nat) : L :=
  if j == 0 then T else if j ≤ i then pos (mk (i-1) j) else F

/-- `count_range(xs, lo, hi)`: entre `lo` y `hi` de los literales `xs` son ciertos. -/
def bCounter (mk : Nat → Nat → Atom) (xs : List L) (lo hi : Nat) : List E :=
  let n := xs.length
  if lo == 0 && hi == n then []
  else if lo == n || hi == 0 then xs.flatMap fun x => add [if lo != 0 then x else x.neg]
  else
    let len := min (hi+1) n
    ((xs.zipIdx).flatMap fun (x, i) => (upto 1 (len+1)).flatMap fun j =>
      let y := if j ≤ i+1 then pos (mk i j) else F
      (if j ≤ i+1 then [Ev.decl (mk i j)] else []) ++
      add [(cntPrev mk i j).neg, y] ++ add [(cntPrev mk i (j-1)).neg, x.neg, y] ++
      add [y.neg, cntPrev mk i j, cntPrev mk i (j-1)] ++ add [y.neg, cntPrev mk i j, x]) ++
    add [cntPrev mk n lo] ++ (if hi < len then add [(cntPrev mk n (hi+1)).neg] else [])

def bActive (p : Par) : List E :=
  (low.map fun i => Ev.decl (.occupied i)) ++
  (if p.mezcla then (tail p).map fun i => Ev.decl (.occupied i) else []) ++
  (if p.mezcla then ((tail p).zip (tail p).tail).flatMap fun (a, b) => add [(active p b).neg, active p a]
   else []) ++
  add [active p 0] ++ add [active p 1] ++ add [active p 2, active p 3] ++
  bCounter .count (low.map (active p)) (p.size - p.h) (p.size - p.h)

def bLive1 (p : Par) (u v : Nat) : List E :=
  let o := ord p u v
  if isF o then [] else
    let g : L := pos (.live u v)
    [Ev.decl (.live u v)] ++ add [g.neg, active p u] ++ add [g.neg, active p v] ++ add [g.neg, o] ++
    add [(active p u).neg, (active p v).neg, o.neg, g] ++
    (if (allowed p u v).isEmpty then add [g.neg] else [])

def bLive (p : Par) (i j : Nat) : List E :=
  (if fixed p i j || rev p i j then [] else [Ev.decl (.before i j)]) ++ bLive1 p i j ++ bLive1 p j i

/-- La primera marca va antes que los altos, que las demás marcas y que las genéricas. -/
def bPrimero (p : Par) : List E :=
  if p.primero then (high p ++ (mark p).drop 1 ++ vmk p).flatMap fun j => add [ord p (m p) j] else []

def bTurn (g : List Nat) : List E :=
  (match g with | [i, j, l] => [Ev.decl (.turn i j l)] | _ => []) ++
  (perms3 g).flatMap fun (i, j, l) =>
    if isF (t.L i j) || isF (t.L j l) then []
    else add [(t.L i j).neg, (t.L j l).neg, t.L i l]

def signs3 (g : List Nat) : L := match g with | [i, j, l] => turn i j l | _ => T

/-- Ni cuatro marcas o posteriores en copa ni cuatro altos en tapa; la cola del último posterior
es tapa; la del último del núcleo, copa (con `mezcla`, la que forman los cuatro elegidos). -/
def bCups (p : Par) : List E :=
  ((combs 4 (mark p ++ posL p)).flatMap fun
    | [i, j, k, l] => add [(turn i j k).neg, (turn j k l).neg] | _ => []) ++
  ((combs 3 (tail2 p)).flatMap fun g => add [(signs3 g).neg]) ++
  (if p.cola2 != 0 then (combs 2 (tail2 p)).flatMap fun
      | [j, k] => add [(turn (tl0 p - 1) j k).neg] | _ => [] else []) ++
  ((combs 4 (high p)).flatMap fun
    | [i, j, k, l] => add [turn i j k, turn j k l] | _ => []) ++
  (if p.mezcla then
    ((after p).filterMap fun x => if isTail p x then none else some (Ev.decl (.sel x))) ++
    bCounter .countSel ((after p).map (selL p)) 4 4 ++
    (combs 3 (after p)).flatMap fun
      | [a, b, c] => add [(selL p a).neg, (selL p b).neg, (selL p c).neg, turn a b c] | _ => []
   else if p.nada then (combs 5 (tail p)).flatMap fun
      | [a, b, c, d, e] => [true, false].flatMap fun k =>
        add [(turn a b c).col (!k), (turn b c d).col (!k), (turn c d e).col (!k)]
      | _ => []
   else (combs 3 (tail p)).flatMap fun g => add [signs3 g])

def bLast (i : Nat) : List E :=
  let z : L := pos (.last i)
  [Ev.decl (.last i)] ++ add [z.neg, active p i] ++
  ((mark p ++ vmk p).flatMap fun j => add [z.neg, t.L j i]) ++
  ((core p).flatMap fun j => if j != i then add [z.neg, (t.L i j).neg] else []) ++
  (if p.mezcla then (combs 2 (after p)).flatMap fun
      | [j, l] => add [z.neg, (selL p j).neg, (selL p l).neg, turn i j l] | _ => []
   else if p.nada then [] else (combs 2 (tail p)).flatMap fun
      | [j, l] => add [z.neg, turn i j l] | _ => [])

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

/-- Testigos: cada bajo ocupado ocupa sus esquinas; los altos terminan una copa (salvo con
`libres`); las marcas, las genéricas y los posteriores terminan una tapa desde el núcleo, y los
posteriores también sin cada punto del núcleo. -/
def bWitness : List E :=
  (low.flatMap fun i => [1,2,3].flatMap fun x =>
    if corner i x then
      add ((active p i).neg :: (((names p).filter fun u =>
        u != i && !isF (t.L u i) && (t.A u i).contains (x, sh i (x-1))).map fun u =>
          bothL (t.I true u i x) (t.I false u i (sh i (x-1))))) else []) ++
  (if p.libres then [] else (high p).flatMap fun i =>
    add (((prefix' p).filter (· != i)).map fun j => t.I true j i 4)) ++
  ((mark p ++ vmk p).flatMap fun i => add (((core p).filter (· != i)).map fun j => t.I false j i 4)) ++
  ((posL p).flatMap fun i =>
    add ((core p).map fun j => t.I false j i 4) ++
    (core p).flatMap fun u => add (((core p).filter (· != u)).map fun j => t.I false j i 4))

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
      (if isLow j || (isHigh p j && c && !p.libres) || ((isMark p j || isPos p j || isVmk p j) && !c)
       then add ((active p j).neg :: choices)
       else after.flatMap fun l => add ((t.I c j l (r+1)).neg :: choices))

def bGrow (i j l : Nat) : List E :=
  [true, false].flatMap fun c =>
    let s := (turn i j l).col c
    (upto 1 5).flatMap fun r =>
      let x := t.I c i j r
      add [x.neg, (t.L j l).neg, s.neg, t.I c j l (r+1)] ++
      (if 2 ≤ r then add [x.neg, (t.L j l).neg, s.neg, t.I c i l r] ++
        add [(t.I c i l r).neg, (t.L i j).neg, (t.L j l).neg, s, x] else [])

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
  [fun (_ : Unit) => bPrimero p] ++
  ((combs 3 (names p)).map fun g (_ : Unit) => bTurn t g) ++
  [fun (_ : Unit) => bCups p] ++ ((core p).map fun i (_ : Unit) => bLast t i) ++
  [fun (_ : Unit) => bSomeLast p] ++
  (ps.map fun q (_ : Unit) => bInc t q.1 q.2) ++
  [fun (_ : Unit) => bWitness t] ++
  ((names p).map fun j (_ : Unit) => bExtreme t j) ++
  (ts.map fun q (_ : Unit) => bGrow t q.1 q.2.1 q.2.2) ++
  (ts.map fun q (_ : Unit) => bPaths t q.1 q.2.1 q.2.2) ++
  ((combs 4 (names p)).map fun g (_ : Unit) =>
    (orders (fun i j => !isF (ord p i j)) 4 g).flatMap fun
      | [i, j, k, l] => bPacket t reach i j k l | _ => [])

end GenF

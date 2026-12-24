import Std.Data.HashMap
import Std.Tactic.BVDecide.LRAT
import Std.Tactic.BVDecide.LRAT.Internal.Add
import Std.Tactic.BVDecide.LRAT.Internal.Delete
import Std.Tactic.BVDecide.LRAT.Internal.Empty
/-!
Fórmulas simbólicas y su comprobación con certificados, para cualquier tipo de átomos.
No usa Mathlib. Es lo de `../genG/GenG.lean` y `CheckG.lean` sin atarlo a los átomos de G.

Una fórmula es una lista de bloques; cada bloque da declaraciones y cláusulas en orden.
`check bs cert` numera los átomos, traduce las cláusulas y pasa cada paso del certificado por el
comprobador verificado de la biblioteca de Lean. `check_sound`: si responde `true`, ninguna
valoración de los átomos cumple todas las cláusulas. Ni la numeración ni el lector del
certificado son de confianza.
-/
namespace Sym
open Std.Sat Std.Tactic.BVDecide

structure Lit (α : Type) where
  sign : Bool
  atom : α
  deriving DecidableEq, Repr

variable {α : Type}

def pos (a : α) : Lit α := ⟨true, a⟩
def Lit.neg (l : Lit α) : Lit α := ⟨!l.sign, l.atom⟩
/-- `l` si el color es copa y su negación si es tapa. -/
def Lit.col (l : Lit α) (c : Bool) : Lit α := if c then l else l.neg

abbrev Clause (α : Type) := List (Lit α)

inductive Ev (α : Type) where
  | decl (a : α)
  | clause (c : Clause α)

abbrev Block (α : Type) := Unit → List (Ev α)

/-- La cláusula se cumple con la valoración `v`. -/
def Holds (v : α → Prop) (c : Clause α) : Prop :=
  ∃ l ∈ c, if l.sign then v l.atom else ¬ v l.atom

def clausesOf (bs : List (Block α)) : List (Clause α) :=
  bs.flatMap fun f => (f ()).filterMap fun | .clause c => some c | .decl _ => none

def Input (bs : List (Block α)) (v : α → Prop) : Prop := ∀ c ∈ clausesOf bs, Holds v c
def Unsat (bs : List (Block α)) : Prop := ∀ v, ¬ Input bs v

/-! ### Tablas: solo aceleran la evaluación; `Memo.get_eq` dice que no cambian nada. -/

structure Memo {β : Type} (f : Nat → β) where
  arr : Array β
  ok : ∀ i (h : i < arr.size), arr[i] = f i

def Memo.mk' {β : Type} (n : Nat) (f : Nat → β) : Memo f :=
  ⟨Array.ofFn (fun i : Fin n => f i), by intro i h; simp⟩

def Memo.get {β : Type} {f : Nat → β} (m : Memo f) (i : Nat) : β :=
  if h : i < m.arr.size then m.arr[i] else f i

theorem Memo.get_eq {β : Type} {f : Nat → β} (m : Memo f) (i : Nat) : m.get i = f i := by
  unfold Memo.get; split
  · exact m.ok i _
  · rfl

/-! ### Combinaciones y órdenes, en el orden de Python -/

def combs {β : Type} : Nat → List β → List (List β)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: l => (combs n l).map (a :: ·) ++ combs (n+1) l

def upto (a b : Nat) : List Nat := (List.range (b - a)).map (a + ·)

def perms3 : List Nat → List (Nat × Nat × Nat)
  | [a, b, c] => [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
  | _ => []

def sort3 (i j k : Nat) : Nat × Nat × Nat :=
  let (a, b) := if i < j then (i, j) else (j, i)
  if k < a then (k, a, b) else if k < b then (a, k, b) else (a, b, k)

/-- Ordenaciones de una lista compatibles con los órdenes fijos. -/
def orders (ok : Nat → Nat → Bool) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [a] => [[a]]
  | n+1, l => l.flatMap fun i =>
      let rest := l.filter (· != i)
      if rest.all (ok i) then (orders ok n rest).map (i :: ·) else []

/-! ### Numeración -/

variable [DecidableEq α] [Hashable α]

structure Numbering (α : Type) [DecidableEq α] [Hashable α] where
  num : Std.HashMap α Nat := {}
  names : Array α := #[]

def Numbering.decl (t : Numbering α) (a : α) : Numbering α :=
  if t.num.contains a then t else ⟨t.num.insert a t.names.size, t.names.push a⟩

/-- Numera por orden de declaración, igual que `exportCNF` (aquí desde 0). -/
def numbering (bs : List (Block α)) : Numbering α :=
  bs.foldl (init := {}) fun t f => (f ()).foldl (init := t) fun t ev =>
    match ev with | .decl a => t.decl a | .clause _ => t

namespace Numbering
variable (t : Numbering α)

/-- El literal numérico, solo si la tabla inversa devuelve el mismo átomo. -/
def lit (l : Lit α) : Option (Literal Nat) :=
  match t.num[l.atom]? with
  | some n => if t.names[n]? = some l.atom then some (n, l.sign) else none
  | none => none

def clause : Clause α → CNF.Clause Nat → Option (CNF.Clause Nat)
  | [], acc => some acc
  | l :: ls, acc =>
    match t.lit l with
    | some (n, s) => clause ls (acc.add n s)
    | none => none

def events : List (Ev α) → CNF Nat → Option (CNF Nat)
  | [], f => some f
  | .decl _ :: es, f => events es f
  | .clause c :: es, f =>
    match t.clause c .empty with
    | some d => events es (f.add d)
    | none => none

def formula : List (Block α) → CNF Nat → Option (CNF Nat)
  | [], f => some f
  | b :: bs, f =>
    match t.events (b ()) f with
    | some g => formula bs g
    | none => none

/-! Cualquier valoración que cumpla la fórmula simbólica cumple la numérica. -/

open Classical in
/-- Valor de cada número: el del átomo que figura en la tabla inversa. -/
noncomputable def val (v : α → Prop) (n : Nat) : Bool :=
  match t.names[n]? with
  | some a => decide (v a)
  | none => false

variable {t} {v : α → Prop}

theorem lit_val {l : Lit α} {n : Nat} {s : Bool} (e : t.lit l = some (n, s))
    (hl : if l.sign then v l.atom else ¬ v l.atom) : t.val v n = s := by
  unfold lit at e
  split at e
  · split at e
    · rename_i nm
      cases e
      unfold val
      rw [nm]
      cases hs : l.sign <;> simp_all
    · cases e
  · cases e

theorem clause_sat {c : Clause α} {acc r : CNF.Clause Nat} (e : t.clause c acc = some r)
    (hc : Holds v c ∨ acc.Sat (t.val v)) : r.Sat (t.val v) := by
  induction c generalizing acc with
  | nil =>
    cases e
    rcases hc with ⟨_, m, _⟩ | s
    · cases m
    · exact s
  | cons l ls ih =>
    unfold clause at e
    split at e
    · rename_i n s hl
      refine ih e ?_
      rcases hc with ⟨x, m, hx⟩ | sat
      · rcases List.mem_cons.mp m with rfl | m
        · exact .inr (CNF.Clause.sat_add.mpr (.inl (lit_val hl hx)))
        · exact .inl ⟨x, m, hx⟩
      · exact .inr (CNF.Clause.sat_add.mpr (.inr sat))
    · cases e

theorem events_sat {es : List (Ev α)} {f g : CNF Nat} (e : t.events es f = some g)
    (he : ∀ c, Ev.clause c ∈ es → Holds v c) (hf : f.Sat (t.val v)) : g.Sat (t.val v) := by
  induction es generalizing f with
  | nil => cases e; exact hf
  | cons ev es ih =>
    have rest : ∀ c, Ev.clause c ∈ es → Holds v c := fun c m => he c (List.mem_cons_of_mem _ m)
    cases ev with
    | decl a => exact ih e rest hf
    | clause c =>
      unfold events at e
      split at e
      · rename_i d hd
        exact ih e rest (CNF.sat_add.mpr ⟨clause_sat hd (.inl (he c List.mem_cons_self)), hf⟩)
      · cases e

theorem formula_sat {bs : List (Block α)} {f g : CNF Nat} (e : t.formula bs f = some g)
    (hb : ∀ b ∈ bs, ∀ c, Ev.clause c ∈ b () → Holds v c) (hf : f.Sat (t.val v)) :
    g.Sat (t.val v) := by
  induction bs generalizing f with
  | nil => cases e; exact hf
  | cons b bs ih =>
    unfold formula at e
    split at e
    · rename_i d hd
      exact ih e (fun x m => hb x (List.mem_cons_of_mem _ m))
        (events_sat hd (hb b List.mem_cons_self) hf)
    · cases e

end Numbering

/-- La CNF numérica: mismas cláusulas y mismo orden que el fichero de `exportCNF`. -/
def cnf (bs : List (Block α)) : Option (CNF Nat) := (numbering bs).formula bs .empty

theorem unsat_of_cnf {bs : List (Block α)} {f : CNF Nat} (e : cnf bs = some f) (u : f.Unsat) :
    Unsat bs := by
  intro v hv
  refine CNF.unsat_iff_not_sat.mp u ((numbering bs).val v)
    (Numbering.formula_sat e (fun b hb c hc => hv c ?_) CNF.sat_empty)
  exact List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨.clause c, hc, rfl⟩⟩

/-! ### Certificados como texto ASCII compacto (`../genG/empaquetar_lrat.c`)

El certificado se lee y se comprueba paso a paso, sin guardarlo entero en memoria. El lector no es
de confianza: diga lo que diga, `run` solo añade cláusulas que `State.checkRup`, el comprobador
verificado de la biblioteca de Lean, acepta a partir de las anteriores. -/

open LRAT.Internal (State)

@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

partial def readNat (s : String) (i : Nat) (x sh : UInt64) : Nat × Nat :=
  let c := byteAt s i
  let x := x ||| ((c.toUInt64 &&& 63) <<< sh)
  if c &&& 64 != 0 then readNat s (i+1) x (sh+6) else (x.toNat, i+1)

/-- Distancias hacia atrás desde `id`. -/
partial def readRefs (s : String) (id i n : Nat) (x sh : UInt64) (out : Array Nat) :
    Array Nat × Nat :=
  if n == 0 || s.utf8ByteSize ≤ i then (out, i) else
  let c := byteAt s i
  let x := x ||| ((c.toUInt64 &&& 63) <<< sh)
  if c &&& 64 != 0 then readRefs s id (i+1) n x (sh+6) out
  else readRefs s id (i+1) (n-1) 0 0 (out.push (id - x.toNat))

partial def readLits (s : String) (i n : Nat) (x sh : UInt64) (out : CNF.Clause Nat) :
    CNF.Clause Nat × Nat :=
  if n == 0 || s.utf8ByteSize ≤ i then (out, i) else
  let c := byteAt s i
  let x := x ||| ((c.toUInt64 &&& 63) <<< sh)
  if c &&& 64 != 0 then readLits s (i+1) n x (sh+6) out
  else readLits s (i+1) (n-1) 0 0 (out.add ((x >>> 1).toNat - 1) (x &&& 1 == 0))

inductive Step where
  | last (hints : Array Nat)
  | add (c : CNF.Clause Nat) (hints : Array Nat)
  | del (ids : Array Nat)

/-- El paso que empieza en el byte `i` y dónde acaba; `id` es el número del próximo lema. -/
def readStep (s : String) (i id : Nat) : Step × Nat :=
  if s.utf8ByteSize ≤ i then (.last #[], i) else
  let (t, i) := readNat s i 0 0
  if t == 0 then
    let (n, i) := readNat s i 0 0
    let (ds, i) := readRefs s id i n 0 0 #[]
    (.del ds, i)
  else
    let (c, i) := readLits s i (t-1) 0 0 .empty
    let (n, i) := readNat s i 0 0
    let (hs, i) := readRefs s id i n 0 0 #[]
    if t == 1 then (.last hs, i) else (.add c hs, i)

/-- Comprueba el certificado desde el byte `i`; `n` limita los pasos. -/
def run (s : String) : Nat → Nat → Nat → State → Bool
  | 0, _, _, _ => false
  | n+1, i, id, st =>
    match readStep s i id with
    | (.last hs, _) => st.checkEmpty hs
    | (.add c hs, j) => if st.checkRup c hs then run s n j (id+1) (st.add c) else false
    | (.del ids, j) => run s n j id (st.deleteMany ids)

theorem run_sound (s : String) (n : Nat) : ∀ (i id : Nat) (st : State),
    run s n i id st = true → st.toCNF.Unsat := by
  induction n with
  | zero => intro i id st h; simp [run] at h
  | succ n ih =>
    intro i id st h
    unfold run at h
    split at h
    · exact CNF.unsat_of_entails_clause_unsat (c := .empty) (by simp)
        (LRAT.Internal.State.entails_clause_empty_of_checkEmpty h)
    · split at h
      · rename_i c hs _ _ ok
        exact CNF.unsat_of_entails_unsat (ih _ _ _ h)
          (LRAT.Internal.State.entails_add_of_entails_clause
            (LRAT.Internal.State.entails_clause_of_checkRup ok))
      · cases h
    · exact CNF.unsat_of_entails_unsat (ih _ _ _ h) LRAT.Internal.State.entails_deleteMany

/-- Comprueba un certificado en texto contra una fórmula simbólica. -/
def check (bs : List (Block α)) (cert : String) : Bool :=
  match cnf bs with
  | some f =>
    let (id, i) := readNat cert 0 0 0
    run cert (cert.utf8ByteSize + 1) i id (.ofCNF f)
  | none => false

/-- **Corrección del comprobador.** -/
theorem check_sound {bs : List (Block α)} {cert : String} (ok : check bs cert = true) :
    Unsat bs := by
  unfold check at ok
  split at ok
  · rename_i f hf
    refine unsat_of_cnf hf ?_
    have u := run_sound _ _ _ _ _ ok
    simpa using u
  · cases ok

/-- Escribe el cuerpo del CNF y devuelve (variables, cláusulas). -/
def exportCNF [Repr α] (bs : List (Block α)) (path : System.FilePath) : IO (Nat × Nat) := do
  let out ← IO.FS.Handle.mk path .write
  let mut num : Std.HashMap α Nat := {}
  let mut nc := 0
  let mut buf := ""
  for f in bs do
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

end Sym

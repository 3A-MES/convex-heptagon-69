import GenG
import Std.Tactic.BVDecide.LRAT
/-!
Comprobador en Lean de las fórmulas G(k, h), sin fichero CNF por medio. No usa Mathlib.

`checkG k h prueba` numera los átomos, traduce `clauses k h` a una CNF numérica y pasa la
prueba LRAT por el comprobador verificado de la biblioteca de Lean (`LRAT.check`).
`checkG_sound` demuestra que, si responde `true`, entonces `GenG.Unsat k h`: es la hipótesis
que piden los campos de `CasesG GenG.Unsat` (`../leanG/ES7/GUnsat.lean`).

La numeración no es de confianza: cada literal se contrasta con la tabla inversa, y con eso
basta para trasladar cualquier valoración de los átomos a los números. Tampoco lo es el lector
de certificados: `checkS_sound` vale devuelva lo que devuelva `decode`.
-/
namespace GenG
open Std.Sat Std.Tactic.BVDecide

/-- Número de cada átomo y tabla inversa. -/
structure Numbering where
  num : Std.HashMap Atom Nat := {}
  names : Array Atom := #[]

def Numbering.decl (t : Numbering) (a : Atom) : Numbering :=
  if t.num.contains a then t else ⟨t.num.insert a t.names.size, t.names.push a⟩

/-- Numera por orden de declaración, igual que `exportG` (aquí desde 0). -/
def numbering (k h : Nat) : Numbering :=
  (blocks k h).foldl (init := {}) fun t f => (f ()).foldl (init := t) fun t ev =>
    match ev with | .decl a => t.decl a | .clause _ => t

namespace Numbering
variable (t : Numbering)

/-- El literal numérico, solo si la tabla inversa devuelve el mismo átomo. -/
def lit (l : Lit) : Option (Literal Nat) :=
  match t.num[l.atom]? with
  | some n => if t.names[n]? = some l.atom then some (n, l.sign) else none
  | none => none

def clause : Clause → CNF.Clause Nat → Option (CNF.Clause Nat)
  | [], acc => some acc
  | l :: ls, acc =>
    match t.lit l with
    | some (n, s) => clause ls (acc.add n s)
    | none => none

def events : List Ev → CNF Nat → Option (CNF Nat)
  | [], f => some f
  | .decl _ :: es, f => events es f
  | .clause c :: es, f =>
    match t.clause c .empty with
    | some d => events es (f.add d)
    | none => none

def formula : List Block → CNF Nat → Option (CNF Nat)
  | [], f => some f
  | b :: bs, f =>
    match t.events (b ()) f with
    | some g => formula bs g
    | none => none

/-! ### Cualquier valoración que cumpla la fórmula simbólica cumple la numérica -/

open Classical in
/-- Valor de cada número: el del átomo que figura en la tabla inversa. -/
noncomputable def val (v : Atom → Prop) (n : Nat) : Bool :=
  match t.names[n]? with
  | some a => decide (v a)
  | none => false

variable {t} {v : Atom → Prop}

theorem lit_val {l : Lit} {n : Nat} {s : Bool} (e : t.lit l = some (n, s))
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

theorem clause_sat {c : Clause} {acc r : CNF.Clause Nat} (e : t.clause c acc = some r)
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

theorem events_sat {es : List Ev} {f g : CNF Nat} (e : t.events es f = some g)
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

theorem formula_sat {bs : List Block} {f g : CNF Nat} (e : t.formula bs f = some g)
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

/-- La CNF numérica de G(k, h): mismas cláusulas y mismo orden que el fichero de `exportG`. -/
def cnfG (k h : Nat) : Option (CNF Nat) := (numbering k h).formula (blocks k h) .empty

/-- Si la CNF numérica es insatisfacible, también lo es la fórmula simbólica. -/
theorem unsat_of_cnfG {k h : Nat} {f : CNF Nat} (e : cnfG k h = some f) (u : f.Unsat) :
    Unsat k h := by
  intro v hv
  refine CNF.unsat_iff_not_sat.mp u ((numbering k h).val v)
    (Numbering.formula_sat e (fun b hb c hc => hv c ?_) CNF.sat_empty)
  exact List.mem_flatMap.mpr ⟨b, hb, List.mem_filterMap.mpr ⟨.clause c, hc, rfl⟩⟩

/-- Comprueba una prueba LRAT contra G(k, h). -/
def checkG (k h : Nat) (proof : Array LRAT.IntAction) : Bool :=
  match cnfG k h with
  | some f => LRAT.check proof f
  | none => false

/-- **Corrección del comprobador.** Una respuesta afirmativa da la hipótesis de `CasesG`. -/
theorem checkG_sound {k h : Nat} {proof : Array LRAT.IntAction}
    (ok : checkG k h proof = true) : Unsat k h := by
  unfold checkG at ok
  split at ok
  · rename_i f hf
    exact unsat_of_cnfG hf (LRAT.check_sound proof f ok)
  · cases ok

/-! ### Certificados como texto ASCII compacto

Los escribe `empaquetar_lrat.c`: números de 6 bits por byte, con 64 si el número sigue. Primero
va el número de cláusulas más uno. Cada lema lleva (literales + 1), los literales, el número de
pistas y las pistas como distancia hacia atrás; un 0 inicial marca un borrado. -/

partial def readNat (b : ByteArray) (i : Nat) (x s : UInt64) : Nat × Nat :=
  let c := b.get! i
  let x := x ||| ((c.toUInt64 &&& 63) <<< s)
  if c &&& 64 != 0 then readNat b (i+1) x (s+6) else (x.toNat, i+1)

partial def readNats (b : ByteArray) (i n : Nat) (x s : UInt64) (out : Array Nat) :
    Array Nat × Nat :=
  if n == 0 || b.size ≤ i then (out, i) else
  let c := b.get! i
  let x := x ||| ((c.toUInt64 &&& 63) <<< s)
  if c &&& 64 != 0 then readNats b (i+1) n x (s+6) out
  else readNats b (i+1) (n-1) 0 0 (out.push x.toNat)

partial def readSteps (b : ByteArray) (i id : Nat) (out : Array LRAT.IntAction) :
    Array LRAT.IntAction :=
  if b.size ≤ i then out else
  let (t, i) := readNat b i 0 0
  if t == 0 then
    let (n, i) := readNat b i 0 0
    let (ds, i) := readNats b i n 0 0 #[]
    readSteps b i id (out.push (.del (ds.map (id - ·))))
  else
    let (ls, i) := readNats b i (t-1) 0 0 #[]
    let (n, i) := readNat b i 0 0
    let (hs, i) := readNats b i n 0 0 #[]
    let hints := hs.map (id - ·)
    if t == 1 then out.push (.addEmpty id hints) else
    let c := ls.map fun (x : Nat) =>
      if x % 2 == 1 then -(Int.ofNat (x/2)) else Int.ofNat (x/2)
    readSteps b i (id+1) (out.push (.addRup id c hints))

def decode (s : String) : Array LRAT.IntAction :=
  let b := s.toUTF8
  let (id, i) := readNat b 0 0 0
  readSteps b i id #[]

/-- Comprueba un certificado en texto contra G(k, h). -/
def checkS (k h : Nat) (cert : String) : Bool := checkG k h (decode cert)

theorem checkS_sound {k h : Nat} {cert : String} (ok : checkS k h cert = true) : Unsat k h :=
  checkG_sound ok

end GenG

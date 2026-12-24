import Sym
/-!
Certificados en trozos, para los que no caben de una vez en memoria.

`Sym.check` recibe el certificado como un solo texto, y compilar el módulo que lo contiene pide
unas tres veces su tamaño. `checkL` lo recibe como una lista de textos, cortada entre un paso y el
siguiente (`partir_cert.c`). Cada trozo va en su propio módulo: compilarlo pide solo lo que ocupa
ese trozo, y al comprobar se lee del disco según hace falta.

El corte no es de confianza: cada trozo sigue desde el estado que dejó el anterior, y solo se
añaden cláusulas que acepta `State.checkRup`, como en `Sym.run`.
-/
namespace Sym
open Std.Sat Std.Tactic.BVDecide
open LRAT.Internal (State)
variable {α : Type} [DecidableEq α] [Hashable α]

/-- Cómo acaba un trozo: con la cláusula vacía, con un error o con el estado para el siguiente. -/
inductive Part where
  | done
  | bad
  | more (id : Nat) (st : State)

/-- Como `run`, pero al acabarse el texto entrega el estado. -/
def runPart (s : String) : Nat → Nat → Nat → State → Part
  | 0, _, _, _ => .bad
  | n+1, i, id, st =>
    if s.utf8ByteSize ≤ i then .more id st else
    match readStep s i id with
    | (.last hs, _) => if st.checkEmpty hs then .done else .bad
    | (.add c hs, j) => if st.checkRup c hs then runPart s n j (id+1) (st.add c) else .bad
    | (.del ids, j) => runPart s n j id (st.deleteMany ids)

/-- Lo que demuestra cada final sobre el estado de partida. -/
def Part.Proves (st : State) : Part → Prop
  | .done => st.toCNF.Unsat
  | .bad => True
  | .more _ st' => st'.toCNF.Unsat → st.toCNF.Unsat

theorem runPart_sound (s : String) (n : Nat) : ∀ (i id : Nat) (st : State),
    (runPart s n i id st).Proves st := by
  induction n with
  | zero => intro i id st; trivial
  | succ n ih =>
    intro i id st
    unfold runPart
    split
    · exact fun h => h
    split
    · split
      · rename_i ok
        exact CNF.unsat_of_entails_clause_unsat (c := .empty) (by simp)
          (LRAT.Internal.State.entails_clause_empty_of_checkEmpty ok)
      · trivial
    · split
      · rename_i c hs j _ ok
        have h := ih j (id+1) (st.add c)
        have e := LRAT.Internal.State.entails_add_of_entails_clause
          (LRAT.Internal.State.entails_clause_of_checkRup ok)
        revert h
        cases runPart s n j (id+1) (st.add c) with
        | done => exact fun h => CNF.unsat_of_entails_unsat h e
        | bad => exact fun _ => trivial
        | more id' st' => exact fun h u => CNF.unsat_of_entails_unsat (h u) e
      · trivial
    · rename_i ids j _
      have h := ih j id (st.deleteMany ids)
      revert h
      cases runPart s n j id (st.deleteMany ids) with
      | done => exact fun h => CNF.unsat_of_entails_unsat h LRAT.Internal.State.entails_deleteMany
      | bad => exact fun _ => trivial
      | more id' st' =>
        exact fun h u => CNF.unsat_of_entails_unsat (h u) LRAT.Internal.State.entails_deleteMany

/-- Los trozos, uno tras otro; el primero desde el byte `i`. -/
def runParts : List String → Nat → Nat → State → Bool
  | [], _, _, _ => false
  | s :: ss, i, id, st =>
    match runPart s (s.utf8ByteSize + 1) i id st with
    | .done => true
    | .bad => false
    | .more id st => runParts ss 0 id st

theorem runParts_sound : ∀ (ss : List String) (i id : Nat) (st : State),
    runParts ss i id st = true → st.toCNF.Unsat := by
  intro ss
  induction ss with
  | nil => intro i id st h; simp [runParts] at h
  | cons s ss ih =>
    intro i id st h
    have p := runPart_sound s (s.utf8ByteSize + 1) i id st
    unfold runParts at h
    split at h
    · rename_i e; rw [e] at p; exact p
    · cases h
    · rename_i id' st' e; rw [e] at p; exact p (ih _ _ _ h)

/-- Comprueba un certificado en trozos contra una fórmula simbólica. -/
def checkL (bs : List (Block α)) (certs : List String) : Bool :=
  match cnf bs, certs with
  | some f, s :: ss =>
    let (id, i) := readNat s 0 0 0
    runParts (s :: ss) i id (.ofCNF f)
  | _, _ => false

/-- **Corrección del comprobador por trozos.** -/
theorem checkL_sound {bs : List (Block α)} {certs : List String} (ok : checkL bs certs = true) :
    Unsat bs := by
  unfold checkL at ok
  split at ok
  · rename_i f s ss hf
    refine unsat_of_cnf hf ?_
    have u := runParts_sound _ _ _ _ ok
    simpa using u
  · cases ok

end Sym
#print axioms Sym.checkL_sound

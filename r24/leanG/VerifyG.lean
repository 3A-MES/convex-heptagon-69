import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ES7.GUnsat

open Lean Elab Command

#check @ES7.Frame.Witnesses.firstG
#check @ES7.Frame.FirstG.before_turn
#check @ES7.Frame.FirstG.separation
#check @ES7.Frame.FirstG.high_bound
#check @ES7.Frame.Witnesses.contactG
#check @ES7.ContactG.toF
#check @ES7.CasesG.iff_forall
#check @ES7.Frame.Witnesses.reduceToF
#check @ES7.seven_of_G_reduction
#check @ES7.GProof.satisfies
#check @ES7.ContactG.realise
#check @ES7.refutationsG_of_unsat
#check @ES7.seven_of_symbolic_G

example {k h : ℕ} (D : ES7.ContactG k h) :
    ∃ v : GenG.Atom → Prop, GenG.Input k h v := D.realise

example (u : ES7.CasesG GenG.Unsat) : ES7.RefutationsG :=
  ES7.refutationsG_of_unsat u

#print axioms ES7.Frame.Witnesses.firstG
#print axioms ES7.Frame.FirstG.separation
#print axioms ES7.Frame.FirstG.high_bound
#print axioms ES7.Frame.Witnesses.contactG
#print axioms ES7.ContactG.toF
#print axioms ES7.CasesG.iff_forall
#print axioms ES7.CasesG.count
#print axioms ES7.refutationsG_of_inputs
#print axioms ES7.seven_of_G_reduction
#print axioms ES7.GProof.satisfies
#print axioms ES7.ContactG.realise
#print axioms ES7.refutationsG_of_unsat
#print axioms ES7.seven_of_symbolic_G

-- Endpoint cases and the first pair removed by the c - 4 correction.
example : ES7.AdmissibleG 0 3 ∧ ES7.AdmissibleG 0 11 := by unfold ES7.AdmissibleG; decide
example : ES7.AdmissibleG 1 2 ∧ ¬ ES7.AdmissibleG 1 1 := by unfold ES7.AdmissibleG; decide
example : ES7.AdmissibleG 9 10 ∧ ¬ ES7.AdmissibleG 9 11 := by unfold ES7.AdmissibleG; decide
example : ES7.AdmissibleG 18 1 ∧ ¬ ES7.AdmissibleG 18 2 := by unfold ES7.AdmissibleG; decide
example (h : ℕ) : ¬ ES7.AdmissibleG 19 h := by unfold ES7.AdmissibleG; omega

-- Audit every ES7 and GenG declaration in this import graph, including private helpers
-- and all the kernel declarations generated from the H12 and K10 plans.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fields := getStructureFields env ``ES7.CasesG
  unless fields.size == 142 do throwError "Unexpected case count {fields.size}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let visible := (privateToUserName? name).getD name
    if (`ES7).isPrefixOf visible || (`GenG).isPrefixOf visible || (`CompileRUP).isPrefixOf visible then
      let uses ← collectAxioms name
      unless uses.all (allowed.contains ·) do
        throwError "Unexpected dependency for {name} {uses}"
      count := count + 1
  logInfo m!"Checked {count} project declarations and {fields.size} explicit G fields"

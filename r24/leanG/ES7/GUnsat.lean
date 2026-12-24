import ES7.GRealise
import ES7.ReductionG

/-! No external checker is invoked here. Each of the 142 inputs is exactly
the symbolic formula defined in GenG, under an explicit Unsat hypothesis. -/

namespace ES7

theorem refutationsG_of_unsat (u : CasesG GenG.Unsat) : RefutationsG :=
  refutationsG_of_inputs GenG.Input (fun _ _ _ _ D => D.realise) u

/-- Composition with the original terminal and F results, exposing the
142 positive-k assumptions directly in terms of GenG.Input. -/
theorem seven_of_symbolic_G
    (terminal : ∀ {S : Finset Point} (F : Frame S),
      GeneralPosition S → ¬ HasHeptagon S → F.Terminal)
    (excludeF : ∀ h, 3 ≤ h → h ≤ 11 → Contact false h → False)
    (u : CasesG GenG.Unsat) (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S :=
  seven_of_G_reduction terminal excludeF (refutationsG_of_unsat u) S size gp

end ES7

import ES7.TerminalModel
import GCert.T24

/-! `terminal_bound` de Ali Uyar (`ES7/Terminal.lean`) con la refutación T24 comprobada por
evaluación nativa. El enunciado y el resto de la demostración son los suyos. -/

namespace ES7

theorem terminal_bound_native {S : Finset Point} (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : F.Terminal := by
  apply Frame.terminal_of_exact
  intro K W c x pat
  obtain ⟨D⟩ := to_window gp avoid pat
  obtain ⟨B⟩ := D.board
  exact T24.unsat_native (T24.meaning B) (T24.satisfies B)

end ES7

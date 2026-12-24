import ES7.GGrow

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem fullBlock : Good D (bFull k h) := by
  unfold bFull
  split
  next eq =>
    have count := beq_iff_eq.mp eq
    rw [flat]
    intro i hi
    have li := List.mem_range.mp hi
    simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false]
    exact D.noLowLast i (decide_eq_true (by omega))
  exact empty D

end ES7.GProof

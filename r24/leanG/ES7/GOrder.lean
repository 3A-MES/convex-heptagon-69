import ES7.GPresent

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l x y : ℕ}

-- Compare the list representation in GenG and Uyar's packed columns once.
set_option maxHeartbeats 3000000 in
theorem shapes :
    ∀ m : Fin 20,
      shape m = [lowColumn m 0,lowColumn m 1,lowColumn m 2,0] ∧
      ∀ a : Fin 4, (a.val < ((shape m).filter (0 < ·)).length ↔
        a.val < 3 ∧ 0 < lowColumn m a) := by
  decide +kernel

theorem shEq (hi : i < 20) (hx : x < 3) : sh i x = lowColumn i x := by
  have eq := (shapes ⟨i,hi⟩).1
  change shape i = _ at eq
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
    rw [sh,eq] <;> rfl

theorem lowExtent (h : ℕ) (hi : i < 20) (hx : x < 4) :
    x < extent h i true ↔ x < 3 ∧ 0 < lowColumn i x := by
  have ne : i ≠ e h := by unfold e; omega
  have co : isCore h i = true := by simp [isCore];omega
  simpa [extent,ne,co] using (shapes ⟨i,hi⟩).2 ⟨x,hx⟩

theorem capExtent (h : ℕ) (hi : i < 20) : extent h i false = lowColumn i 0 := by
  have ne : i ≠ e h := by unfold e; omega
  have co : isCore h i = true := by simp [isCore];omega
  simp [extent,ne,co,shEq hi (by decide : 0 < 3)]

theorem force (hi : D.active i) (hj : D.active j) (ij : i < j)
    (fix : fixed h i j = true) : D.earlier i j := by
  apply D.forced i j _ hi hj
  apply decide_eq_true
  refine ⟨ij,?_⟩
  simp only [fixed,isCore,isHigh,isLow,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at fix
  rcases fix with (lt | ⟨lj,le⟩) | ⟨⟨lo,_⟩,high | ext⟩
  · exact .inl (by omega)
  · have li := ij.trans lj
    have si := (shapes ⟨i,li⟩).1
    have sj := (shapes ⟨j,lj⟩).1
    simp [si,sj,List.zip] at le
    exact .inr (.inl ⟨lj,le⟩)
  · exact .inr (.inr ⟨lo,.inl high.1⟩)
  · refine .inr (.inr ⟨lo,?_⟩)
    by_cases li : i < 20
    · exact .inr (by rwa [capExtent h li] at ext)
    exact .inl (by omega)

theorem rOrd (hi : D.active i) (hj : D.active j) (ne : i ≠ j) :
    reads D (ord h i j) ↔ D.earlier i j := by
  unfold ord
  split
  next ij =>
    split
    next f => exact iff_of_true (rT D) (force D hi hj ij f)
    simp [valG]
  next ij =>
    split
    next f =>
      have ji := force D hj hi (by omega) f
      exact iff_of_false (rF D) (fun u => lt_asymm u ji)
    simp only [rNeg,rPos,valG]
    exact ⟨fun u => D.reverse_lt hj hi ne.symm u,fun u t => lt_asymm u t⟩

theorem liveNe (g : D.live i j) : i ≠ j := by
  rintro rfl
  exact lt_irrefl _ g.2.2

theorem rLive : reads D (live h i j) ↔ D.live i j := by
  unfold live
  split
  next f =>
    refine iff_of_false (rF D) (fun g => ?_)
    have := notF D ((rOrd D g.1 g.2.1 (liveNe D g)).mpr g.2.2)
    simp [f] at this
  simp [valG]

end ES7.GProof

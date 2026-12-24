import ES7.GPivotIn

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem pivotBlock (t : Tabs k h) (j : ℕ) (lj : j < N k h) : Good D (bPivot t j) := by
  rw [bPivot,append,flat,flat]
  constructor
  · intro c _
    rw [flat]
    exact fun r hr => incomingPivots D t c lj hr
  intro r hr
  have br := uptoMem.mp hr
  let before := (names k h).filter fun i =>
    i != j && !(t.O i j (r+1)).isF && (2 ≤ r || !isRej k h j)
  have ok : ∀ i ∈ before, r-1 = 0 → ¬ ContactG.red k h j := by
    intro i hi eq red
    have := (List.mem_filter.mp hi).2
    have small : ¬2 ≤ r := by omega
    simp [rej.mpr red,small] at this
  dsimp only
  split
  · exact empty D
  rw [append,flat,flat]
  constructor
  · intro l hl
    have ll : l < N k h := List.mem_range.mp (List.mem_filter.mp hl).1
    rw [append,append,flat]
    refine ⟨⟨decl _ _,?_⟩,?_⟩
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rO D t j ll br.1 (by omega)]
      exact imp_iff_not_or.mp fun p => p.1
    intro i hi
    split
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rTurn,
        rO D t i lj (show 1 ≤ r+1 by omega) (by omega),Nat.add_sub_cancel]
      exact imp_iff_not_or.mp fun p => imp_iff_not_or.mp fun u =>
        p.2 i (by rw [show r-1+1 = r by omega];exact u) (ok i hi)
    exact empty D
  intro i hi
  rw [addGood,hCons,rNeg,rO D t i lj (by omega) (by omega),Nat.add_sub_cancel,hMap]
  apply imp_iff_not_or.mp
  intro u
  obtain ⟨l,bl,dl⟩ := D.chooseDown j (r-1) i (decide_eq_true (ok i hi))
    (by rw [show r-1+1 = r by omega]; exact u)
  have ll : l < N k h := by unfold N rightS b e;omega
  have g := D.liveO j l _ dl.1
  have nf := notF D ((rO D t j ll br.1 (by omega)).mpr dl.1)
  exact ⟨l,List.mem_filter.mpr ⟨List.mem_range.mpr ll,by simp [liveNe D g,nf]⟩,
    by simpa [valG] using dl⟩

end ES7.GProof

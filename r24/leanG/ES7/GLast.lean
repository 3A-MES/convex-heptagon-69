import ES7.GCups

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem coreLt {i : ℕ} (u : i ∈ core h) : i < N k h := by
  have := List.mem_range.mp u
  unfold N rightS b e
  omega

theorem lastBlock (t : Tabs k h) (i : ℕ) (u : i ∈ core h) : Good D (bLast t i) := by
  simp only [bLast,append,flat,decl,true_and]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,presentActive D (coreLt u : i < N k h)]
    exact imp_iff_not_or.mp fun l => l.1
  · intro j hj
    split
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rL D t i (coreLt hj)]
      exact imp_iff_not_or.mp (D.lastNo i j (decide_eq_true (by have := List.mem_range.mp hj;omega)))
    exact empty D
  · intro g hg
    split
    next j l =>
      have sub := (combo hg).2
      have ord := (orderedUpto _ _).sublist sub
      simp at ord
      have lj := (uptoMem.mp (sub.subset (by simp : j ∈ [j,l]))).1
      have ll := (uptoMem.mp (sub.subset (by simp : l ∈ [j,l]))).2
      simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rTurn]
      unfold leftS at lj ll
      exact imp_iff_not_or.mp (D.lastT i j l (decide_eq_true (by omega)))
    exact empty D
  intro j hj
  simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rTurn]
  apply imp_iff_not_or.mp
  apply D.fallT
  apply decide_eq_true
  simp only [List.mem_append,tail,right,uptoMem,rightS,b,e] at hj
  unfold e
  omega

end ES7.GProof

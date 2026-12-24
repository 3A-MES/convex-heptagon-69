import ES7.GFull

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l : ℕ}

theorem pathsBlock (t : Tabs k h) (lj : j < N k h) (ll : l < N k h) (i : ℕ) :
    Good D (bPaths t i j l) := by
  rw [bPaths,append,append,flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c _
    split
    · exact empty D
    simp only [append,decl,true_and,and_true,addGood,hCons,hNil,rNeg,rPos,valG,or_false,
      rL D t _ lj,rI D t c lj ll (by decide : 1 ≤ 3) (by decide),rCol,← imp_iff_not_or]
    exact ⟨⟨⟨D.fourLive c i j l,D.fourI c i j l⟩,D.fourT c i j l⟩,D.fourE c i j l⟩
  · split
    · exact empty D
    simp only [append,decl,true_and,addGood,hCons,hNil,rNeg,rPos,valG,or_false,
      rL D t _ lj,rI D t true lj ll (by decide : 1 ≤ 4) (by decide),rTurn,← imp_iff_not_or]
    exact ⟨⟨D.fiveLive i j l,D.fiveI i j l⟩,D.fiveT i j l⟩
  split
  · exact empty D
  simp only [append,decl,true_and,addGood,hCons,hNil,rNeg,rPos,valG,or_false,
    rL D t _ lj,rL D t _ ll,rTurn,← imp_iff_not_or]
  exact ⟨D.sixLive i l,D.sixT i j l⟩

end ES7.GProof

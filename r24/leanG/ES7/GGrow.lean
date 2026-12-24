import ES7.GPivot

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l : ℕ}

theorem flipSign (c : Bool) (i j l : ℕ) :
    D.sign (!c) i j l ↔ ¬ D.sign c i j l := by cases c <;> simp [ContactG.sign]

/-- At e the triple filter forces the third point strictly into the
suffix, hence active. The non-extension clause does not contain L j l. -/
theorem afterEndpoint (t : Tabs k h) (ll : l < N k h) (sp : j = e h)
    (tr : isTriple t i j l = true) : D.live j l := by
  simp only [isTriple,Bool.and_eq_true,Bool.not_eq_true'] at tr
  have n := tr.1.2
  rw [tabL t _ (small D ll)] at n
  have jl : j < l := by
    by_contra ng
    have core : isCore h j = false := by simp [isCore,sp,e]
    have fixed' : fixed h l j = true := by simp [fixed,core]
    have eq : ord h j l = F := by simp [ord,ng,fixed']
    simp [live,eq,Lit.isF] at n
  unfold e at sp
  unfold N rightS b e at ll
  exact D.tailLive _ _ (decide_eq_true (by omega))

theorem growBlock (t : Tabs k h) (li : i < N k h) (lj : j < N k h)
    (ll : l < N k h) (tr : isTriple t i j l = true) : Good D (bGrow t i j l) := by
  rw [bGrow,append,append,flat,flat]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c _
    rw [flat]
    intro r hr
    have br := uptoMem.mp hr
    have rr : r < 7 := by unfold lim at br;split at br <;> omega
    rw [append]
    constructor
    · simp only [addGood,hCons,hNil,rNeg,or_false,rCol,rL D t _ ll,
        rI D t c li lj br.1 (by omega),rSucc D t c lj ll rr]
      refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m => ?_
      have := D.growI c i j l _ a g m
      rwa [show r-1+1 = r by omega] at this
    split
    · simp only [append,addGood,hCons,hNil,rNeg,or_false,rCol,rL D t _ ll,rL D t _ lj,
        rI D t c li lj br.1 (by omega),rI D t c li ll br.1 (by omega)]
      constructor
      · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g =>
          imp_iff_not_or.mp fun m => D.raiseI c i j l _ a g m
      refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun b => ?_
      exact or_iff_not_imp_left.mpr fun m => D.lowerI c i j l _ a g b ((flipSign D c i j l).mpr m)
    exact empty D
  · intro r hr
    have br := uptoMem.mp hr
    simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,rL D t _ lj,
      rO D t j ll br.1 (by omega),rO D t i lj (show 1 ≤ r+1 by omega) (by omega),
      Nat.add_sub_cancel]
    refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => or_iff_not_imp_left.mpr fun m => ?_
    have := D.growO i j l _ a g m
    rwa [show r-1+1 = r by omega] at this
  split
  next cond =>
    simp only [Bool.and_eq_true,beq_iff_eq] at cond
    have g := afterEndpoint D t ll cond.1 tr
    simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,
      rI D t true li lj (by decide : 1 ≤ 5) (by decide)]
    exact imp_iff_not_or.mp fun a m => D.topI true j l (D.growI true i j l 4 a g m)
  exact empty D

end ES7.GProof

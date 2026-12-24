import ES7.GWitness

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j r : ℕ}

theorem rej {j k h : ℕ} : isRej k h j = true ↔ ContactG.red k h j := by
  simp [isRej,isCore,ContactG.red]
  unfold b e
  omega

theorem tabO (t : Tabs k h) (i : ℕ) (lj : j < M) (lr : r < 8) :
    t.O i j r = outP k h i j r := by
  rw [Tabs.O,Memo.get_eq]
  unfold M at lj
  unfold pairKey M
  congr 1 <;> omega

def cutoff (k h i j : ℕ) :=
  if i == e h then 2 else if isHigh h i && isRej k h j then 3 else 4

theorem rOut (i j r : ℕ) (pr : 1 ≤ r) (lr : r ≤ 5) :
    reads D (outP k h i j r) ↔ D.O i j (r-1) := by
  change reads D (if r == 1 then live h i j
    else if cutoff k h i j < r || (live h i j).isF || N k h < j + r then F
    else if isRej k h j && r == 2 then live h i j else pos (.extended i j r)) ↔ _
  split
  next eq =>
    have := beq_iff_eq.mp eq
    subst r
    rw [rLive,show 1-1=0 by decide,ContactG.O]
  next ne =>
    have rn : r ≠ 1 := fun e => ne (beq_iff_eq.mpr e)
    split
    next absent =>
      refine iff_of_false (rF D) (fun u => ?_)
      have live' := D.liveO _ _ _ u
      have nf := notF D ((rLive D).mpr live')
      simp only [nf,Bool.or_eq_true,Bool.false_eq_true,or_false] at absent
      apply D.absentO i j (r-1) _ u
      apply decide_eq_true
      rcases absent with below | bound
      · have lb := of_decide_eq_true below
        unfold cutoff at lb
        split at lb
        next sp =>
          have := beq_iff_eq.mp sp
          unfold e at this
          exact .inr (.inl ⟨by unfold ContactG.special;omega,by omega⟩)
        split at lb
        next special =>
          simp only [Bool.and_eq_true] at special
          obtain ⟨hi,red⟩ := special
          have rj := rej.mp red
          simp [isHigh] at hi
          by_cases eq : r = 5
          · exact .inl (by omega)
          exact .inr (.inr (.inl ⟨hi.1,by omega,rj,by omega⟩))
        exact .inl (by omega)
      have := of_decide_eq_true bound
      unfold N rightS b e at this
      exact .inr (.inr (.inr ⟨by unfold ContactG.right;omega,by omega⟩))
    split
    next red =>
      simp only [Bool.and_eq_true,beq_iff_eq] at red
      rw [red.2,rLive]
      exact ⟨D.redO _ _ (decide_eq_true (rej.mp red.1)),D.liveO _ _ _⟩
    simp [valG]

theorem rO (t : Tabs k h) (i : ℕ) (lj : j < N k h) (pr : 1 ≤ r) (lr : r ≤ 5) :
    reads D (t.O i j r) ↔ D.O i j (r-1) := by
  rw [tabO t i (small D lj) (by omega),rOut D _ _ _ pr lr]

theorem outBlock (t : Tabs k h) (li : i < N k h) (lj : j < N k h) :
    Good D (bOut t i j) := by
  rw [bOut,flat]
  intro r hr
  have br := uptoMem.mp hr
  rw [append,append]
  refine ⟨⟨by split <;> simp,?_⟩,?_⟩
  · simp only [addGood,hCons,hNil,rNeg,or_false,
      rO D t i lj (show 1 ≤ r by omega) (by omega),
      rO D t i lj (show 1 ≤ r-1 by omega) (by omega)]
    apply imp_iff_not_or.mp
    intro u
    exact D.downO i j (r-1-1) (by rw [show r-1-1+1=r-1 by omega];exact u)
  simp only [addGood,hCons,hNil,rNeg,or_false,
    rO D t i lj (show 1 ≤ r by omega) (by omega),
    rI D t false li lj (show 1 ≤ 6-r by omega) (by omega)]
  exact imp_iff_not_or.mp fun o a => D.limit _ _ _ _ (decide_eq_true (by omega)) a o

end ES7.GProof

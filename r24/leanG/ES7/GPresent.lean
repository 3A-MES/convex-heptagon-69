import ES7.GEvents

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem presentLow {i : ℕ} (li : i < 20) : reads D (present i) ↔ D.used i := by
  simp [present,isLow,li,valG]

theorem presentActive {i : ℕ} (hi : i < N k h) : reads D (present i) ↔ D.active i := by
  by_cases li : i < 20
  · rw [presentLow D li]
    exact ⟨fun u => .inl u,fun a => D.lowActive a li⟩
  have a : D.active i := .inr ⟨by omega,by unfold N rightS b e at hi; omega⟩
  simp [present,isLow,li,a]

theorem rCount (i j : ℕ) : reads D (cntBefore i j) ↔ D.count i j := by
  unfold cntBefore
  by_cases z : j = 0
  · subst j; simp [D.count0]
  by_cases lt : j ≤ i
  · simp [z,lt,valG,show i-1+1 = i by omega]
  simp [z,lt]
  exact D.countHigh i j (decide_eq_true (by omega))

theorem rNext (i j : ℕ) :
    reads D (if j ≤ i+1 then pos (.count i j) else F) ↔ D.count (i+1) j := by
  split
  · simp [valG]
  simp
  exact D.countHigh (i+1) j (decide_eq_true (by omega))

theorem row (i j : ℕ) (li : i < 20) (pj : 1 ≤ j) :
    let y := if j ≤ i+1 then pos (.count i j) else F
    let x := present i
    Good D ((if j ≤ i+1 then [Ev.decl (.count i j)] else []) ++
      add [(cntBefore i j).neg, y] ++ add [(cntBefore i (j-1)).neg, x.neg, y] ++
      add [y.neg, cntBefore i j, cntBefore i (j-1)] ++ add [y.neg, cntBefore i j, x]) := by
  dsimp only
  simp only [append,branch,decl,empty,addGood,hCons,hNil,rNeg,rCount,rNext,
    presentLow D li,or_false,implies_true,and_self,true_and]
  have inc : D.count i (j-1) → D.used i → D.count (i+1) j := by
    simpa [show j-1+1 = j by omega] using D.incCount i (j-1)
  have prev : D.count (i+1) j → D.count i (j-1) := by
    simpa [show j-1+1 = j by omega] using D.prevCount i (j-1)
  have gr := D.growCount i j
  have same := D.sameCount i j
  tauto

theorem countBlock : Good D (bCount (23-k-h)) := by
  unfold bCount
  split
  next eq =>
    apply (flat D _ _).mpr
    intro i hi
    have li := List.mem_range.mp hi
    simp [addGood,presentLow D li,D.fullUsed i (decide_eq_true ⟨beq_iff_eq.mp eq,li⟩)]
  next =>
    dsimp only
    apply (append D _ _).mpr
    refine ⟨(append D _ _).mpr ⟨?_,?_⟩,?_⟩
    · apply (flat D _ _).mpr
      intro i hi
      apply (flat D _ _).mpr
      exact fun j hj => row D i j (List.mem_range.mp hi) (uptoMem.mp hj).1
    · simp [addGood,rCount,D.totalUsed]
    split
    · simp [addGood,rCount]
      exact D.excess
    exact empty D

theorem presentBlock : Good D (bPresent k h) := by
  have h23 : reads D (present 2) ∨ reads D (present 3) := by
    rw [presentLow D (by decide),presentLow D (by decide)]
    exact D.initial.2.2
  have de : Good D (low.map fun i => Ev.decl (.occupied i)) := by simp [Good]
  unfold bPresent
  simp only [append,de,addGood,hCons,hNil,or_false,h23,countBlock]
  simp [presentLow D (by decide : 0 < 20),presentLow D (by decide : 1 < 20),D.init0,D.init1]

end ES7.GProof

import ES7.GTurn

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem orderedUpto (a b : ℕ) : (upto a b).Pairwise (· < ·) := by
  rw [upto,List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro i j ij; omega)

theorem triple {s : List ℕ} (asc : s.Pairwise (· < ·)) (g : List ℕ)
    (hg : g ∈ combs 3 s) (turns : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, i < j → j < l → D.T i j l) :
    Good D (add [signs3 g]) := by
  rw [addGood,hCons]
  left
  unfold signs3
  split
  next i j l =>
    have sub := (combo hg).2
    have ord := asc.sublist sub
    simp at ord
    exact (rTurn D i j l).mpr (turns i (sub.subset (by simp)) j (sub.subset (by simp))
      l (sub.subset (by simp)) (by omega) (by omega))
  exact rT D

theorem cupsBlock : Good D (bCups k h) := by
  rw [bCups,append,flat,flat]
  constructor
  · intro g hg
    apply triple D (orderedUpto _ _) g hg
    intro i hi j _ l hl ij jl
    have := (uptoMem.mp hi).1
    have := (uptoMem.mp hl).2
    unfold leftS at *
    exact D.tailT i j l (decide_eq_true (by omega))
  have asc : (b k h :: right k h).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨?_,orderedUpto _ _⟩
    intro a ha
    exact (uptoMem.mp ha).1
  intro g hg
  apply triple D asc g hg
  intro i hi j _ l hl ij jl
  have bi : b k h ≤ i := by
    rcases List.mem_cons.mp hi with rfl | m
    · exact le_rfl
    exact (Nat.le_succ _).trans (uptoMem.mp m).1
  have bl : l < rightS k h + 5 := (uptoMem.mp
    ((List.mem_cons.mp hl).resolve_left (by omega))).2
  unfold rightS b e at bl
  unfold b e at bi
  exact D.tailT i j l (decide_eq_true (by omega))

end ES7.GProof

import ES7.GPaths

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l m : ℕ}

/-- The two lookup functions only decide which consequences get emitted.
The geometric implications hold even when both filters retain every case. -/
theorem packetBlock (t : Tabs k h) (reach : Bool → ℕ → ℕ → Bool)
    (six : ℕ → ℕ → Bool) (i : ℕ) (lj : j < N k h) (ll : l < N k h) (lm : m < N k h) :
    Good D (bPacket t reach six i j l m) := by
  simp only [bPacket,append,flat]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,rL D t _ lj,rL D t _ ll,
      rL D t _ lm,← imp_iff_not_or]
    intro a b d u
    by_cases x : D.T j l m
    · exact .inl (D.packet1 true i j l m a b d u x)
    exact .inr x
  · simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,rL D t _ lj,rL D t _ ll,
      rL D t _ lm,← imp_iff_not_or]
    intro a b d
    exact or_iff_not_imp_left.mpr fun u v =>
      Classical.byContradiction fun x => D.packet1 false i j l m a b d u x v
  · simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,rL D t _ lj,rL D t _ ll,
      rL D t _ lm,← imp_iff_not_or]
    intro a b d v
    by_cases x : D.T j l m
    · exact .inl (D.packet3 true i j l m a b d v x)
    exact .inr x
  · simp only [addGood,hCons,hNil,rNeg,or_false,rTurn,rL D t _ lj,rL D t _ ll,
      rL D t _ lm,← imp_iff_not_or]
    intro a b d
    exact or_iff_not_imp_left.mpr fun v w =>
      Classical.byContradiction fun x => D.packet3 false i j l m a b d v x w
  · intro c _
    constructor
    · split
      · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rCol,rL D t _ lj,rL D t _ ll,
          rL D t _ lm,← imp_iff_not_or]
        exact D.four c i j l m
      exact empty D
    split
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rCol,rL D t _ lm,
        ← imp_iff_not_or]
      exact D.polygon c i j l m
    exact empty D
  · split
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rTurn,rL D t _ lm,
        ← imp_iff_not_or]
      exact D.five i j l m
    exact empty D
  split
  · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rTurn,rL D t _ lm,
      ← imp_iff_not_or]
    exact D.six i j l m
  exact empty D

end ES7.GProof

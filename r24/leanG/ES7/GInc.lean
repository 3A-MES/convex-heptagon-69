import ES7.GRank

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j r : ℕ}

theorem rSucc (t : Tabs k h) (c : Bool) (li : i < N k h) (lj : j < N k h)
    (lr : r < 7) : reads D (t.I c i j (r+1)) ↔ D.I c i j r := by
  rw [rI D t c li lj (by omega) (by omega),Nat.add_sub_cancel]

theorem isVarGood (l : Lit) : Good D (isVar l) := by
  unfold isVar; split <;> simp

theorem heightBound {a j h : ℕ} (u : a ∈ heights h j) : a ≤ 4 := by
  unfold heights at u
  split at u
  · by_cases lo : j < 20
    · have all : ∀ i : Fin 20, ((shape i).all (· ≤ 4)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j,lo⟩) a u)
    simp [shape,isLow,lo] at u
    omega
  split at u <;> simp at u <;> omega

theorem yBounds {i j k h x y : ℕ} (mem : (x,y) ∈ allowed k h i j) :
    1 ≤ y ∧ y ≤ 4 := by
  unfold allowed at mem
  split at mem
  · simp at mem
  obtain ⟨⟨a,b⟩,hab,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp m
  have yr := (uptoMem.mp (List.mem_filter.mp hr).1)
  have az : (a,b) ∈ (heights h j).zipIdx 1 := hab
  obtain ⟨_,_,ae⟩ := List.mem_zipIdx az
  have ha : a ∈ heights h j := by rw [ae]; exact List.getElem_mem _
  have := heightBound ha
  change (b,r) = (x,y) at eq
  cases eq
  omega

theorem yEntry {k h i j x y : ℕ} (t : Tabs k h) (lj : j < M) :
    y ∈ ((t.A i j).filter (·.1 == x)).map (·.2) ↔ (x,y) ∈ allowed k h i j := by
  rw [tabA t _ lj]
  constructor
  · intro m
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨m,e⟩ := List.mem_filter.mp ha
    have eq : a = x := beq_iff_eq.mp e
    subst a; exact m
  exact fun m => List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

theorem incColumn (t : Tabs k h) (li : i < N k h) (lj : j < N k h)
    (x : ℕ) (hx : x ∈ upto 1 6) :
    let ys := ((t.A i j).filter (·.1 == x)).map (·.2)
    Good D (match ys.min?, ys.max? with
      | some lo, some hi =>
        add [(t.I true i j x).neg, t.I true i j (x+1), t.I false i j lo] ++
        add [(t.I true i j x).neg, t.I true i j (x+1), (t.I false i j (hi+1)).neg]
      | _, _ => []) := by
  intro ys
  split
  next lo hi mn mx =>
    obtain ⟨ml,least⟩ := List.min?_eq_some_iff.mp mn
    obtain ⟨mh,great⟩ := List.max?_eq_some_iff.mp mx
    have bnd := small D lj
    have blo := yBounds ((yEntry t bnd).mp ml)
    have bhi := yBounds ((yEntry t bnd).mp mh)
    have xx := uptoMem.mp hx
    simp only [append,addGood,hCons,hNil,rNeg,or_false,
      rI D t true li lj xx.1 (by omega),rSucc D t true li lj (show x < 7 by omega),
      rI D t false li lj blo.1 (by omega),rSucc D t false li lj (show hi < 7 by omega)]
    by_cases u : D.I true i j (x-1)
    · by_cases v : D.I true i j x
      · simp [v]
      obtain ⟨a,_,b,_,lab⟩ := D.hasLabel i j u.1
      have l : x-1 ≤ a := (D.rank_iff true i j a b _ lab).mp u
      have r : ¬ x ≤ a := fun e => v ((D.rank_iff true i j a b _ lab).mpr e)
      have mem : b+1 ∈ ys := (yEntry t bnd).mpr (by rw [show x = a+1 by omega]; exact inAllowed D lab)
      have lb := least _ mem
      have ub := great _ mem
      have lpos : D.I false i j (lo-1) := (D.rank_iff false i j a b _ lab).mpr (by simp;omega)
      have hneg : ¬ D.I false i j hi := by
        intro q
        have : hi ≤ b := (D.rank_iff false i j a b _ lab).mp q
        omega
      exact ⟨.inr (.inr lpos),.inr (.inr hneg)⟩
    exact ⟨.inl u,.inl u⟩
  exact empty D

theorem incBlock (t : Tabs k h) (li : i < N k h) (lj : j < N k h) :
    Good D (bInc t i j) := by
  unfold bInc
  dsimp only
  rw [append,flat]
  constructor
  · intro c _
    rw [flat]
    intro r hr
    have range := uptoMem.mp (List.mem_reverse.mp hr)
    have lr : r < 7 := by unfold lim at range; split at range <;> omega
    rw [append]
    constructor
    · split
      · apply isVarGood
      exact empty D
    split
    · simp only [addGood,hCons,hNil,or_false,rNeg,rSucc D t c li lj lr,
        rI D t c li lj range.1 (by omega)]
      apply imp_iff_not_or.mp
      intro q
      have := D.downI c i j (r-1)
      exact this (by rw [show r-1+1 = r by omega]; exact q)
    exact empty D
  split
  · exact empty D
  rw [append,flat]
  refine ⟨incColumn D t li lj,?_⟩
  split
  · rw [flat]
    intro x _
    split
    · exact bothBlock D (plainI _ _ _ _ _) (plainI _ _ _ _ _)
    exact empty D
  exact empty D

end ES7.GProof

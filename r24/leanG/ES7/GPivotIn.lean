import ES7.GOut

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l r : ℕ}

def sources (t : Tabs k h) (c : Bool) (j r : ℕ) :=
  (if isCore h j then core h else names k h).filter fun i =>
    i != j && !(t.I c i j r).isF

theorem srcLt {t : Tabs k h} {c : Bool} (u : i ∈ sources t c j r) : i < N k h := by
  have v := (List.mem_filter.mp u).1
  split at v
  · exact coreLt v
  exact List.mem_range.mp v

theorem pivotChoice (t : Tabs k h) (c : Bool) (lj : j < N k h) (pr : 1 ≤ r) (lr : r ≤ 4)
    (ex : ∃ i < h+25+(6+k), D.pivot c j (r-1) i) :
    Holds (valG D) ((sources t c j r).map fun i => pos (.pivot c j r i)) := by
  obtain ⟨i,bi,p⟩ := ex
  have li : i < N k h := by unfold N rightS b e;omega
  have g := p.1.1
  have nf := notF D ((rI D t c li lj pr (by omega)).mpr p.1)
  rw [hMap]
  refine ⟨i,List.mem_filter.mpr ⟨?_,by simp [liveNe D g,nf]⟩,by simpa [valG] using p⟩
  split
  next co =>
    have lt : j < 20+h := of_decide_eq_true co
    exact coreName (D.prev g (by omega))
  exact List.mem_range.mpr li

theorem initPivot (c : Bool) (r : ℕ)
    (br : r ∈ upto 1 (min (lim c - 2) (extent h j c) + 1))
    (cond : (isLow j || ((j == e h || isHigh h j) && c)) = true)
    (a : D.active j) : ∃ i < h+25+(6+k), D.pivot c j (r-1) i := by
  have range := uptoMem.mp br
  apply D.pivotInit _ _ _ _ a
  apply decide_eq_true
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,isLow,isHigh,decide_eq_true_eq] at cond
  rcases cond with low | ⟨sp | high,rfl⟩
  · refine .inl ⟨low,?_⟩
    cases c
    · simp only [Bool.false_eq_true,ite_false]
      rw [capExtent h low] at range
      omega
    · simp only [ite_true]
      have lr : r-1 < 4 := by unfold lim at range; simp at range; omega
      exact (lowExtent h low lr).mp (by omega)
  · unfold e at sp
    simp [lim] at range
    exact .inr (.inr ⟨rfl,by unfold ContactG.special;omega,by omega⟩)
  simp [lim] at range
  exact .inr (.inl ⟨rfl,high.1,by omega,by omega⟩)

theorem incomingPivots (t : Tabs k h) (c : Bool) (lj : j < N k h)
    (hr : r ∈ upto 1 (min (lim c - 2) (extent h j c) + 1)) :
    let later := (names k h).filter fun l => j != l && !(t.I c j l (r+1)).isF
    let srcs := sources t c j r
    let choices := srcs.map fun i => pos (.pivot c j r i)
    Good D (if later.isEmpty then [] else
      (srcs.flatMap fun i =>
        let p := pos (.pivot c j r i)
        [Ev.decl (.pivot c j r i)] ++ add [p.neg, t.I c i j r] ++
        later.flatMap fun l => if l != i && !(t.L i l).isF
          then add [p.neg, (t.I c j l (r+1)).neg, (turn i j l).col c] else []) ++
      (if isLow j || ((j == e h || isHigh h j) && c) then add ((present j).neg :: choices)
       else later.flatMap fun l => add ((t.I c j l (r+1)).neg :: choices))) := by
  intro later srcs choices
  have ll : ∀ l ∈ later, l < N k h := fun _ m => List.mem_range.mp (List.mem_filter.mp m).1
  have br := uptoMem.mp hr
  have rr : r ≤ 4 := by unfold lim at br;split at br <;> omega
  split
  · exact empty D
  rw [append,flat]
  constructor
  · intro i hi
    have li := srcLt hi
    rw [append,append,flat]
    refine ⟨⟨decl _ _,?_⟩,?_⟩
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rI D t c li lj br.1 (by omega)]
      exact imp_iff_not_or.mp fun p => p.1
    intro l hl
    split
    · simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,rCol,
        rSucc D t c lj (ll l hl) (show r < 7 by omega)]
      exact imp_iff_not_or.mp fun p => imp_iff_not_or.mp fun u =>
        p.2 l (by rw [show r-1+1 = r by omega];exact u)
    exact empty D
  split
  next cond =>
    rw [addGood,hCons,rNeg,presentActive D lj]
    exact imp_iff_not_or.mp fun a => pivotChoice D t c lj br.1 rr (initPivot D c r hr cond a)
  rw [flat]
  intro l hl
  rw [addGood,hCons,rNeg,rSucc D t c lj (ll l hl) (by omega)]
  apply imp_iff_not_or.mp
  intro u
  exact pivotChoice D t c lj br.1 rr (D.pivotCont c j (r-1) l
    (by rw [show r-1+1 = r by omega];exact u))

end ES7.GProof

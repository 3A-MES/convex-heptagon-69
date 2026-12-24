import ES7.GInc

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j x : ℕ}

theorem coreName {i h : ℕ} (u : i < h+20) : i ∈ core h :=
  List.mem_range.mpr (by omega)

theorem lowLt {k h i : ℕ} (u : i < 20) : i < N k h :=
  coreLt (coreName (by omega))

theorem cornerLabel (ai : D.active i) (li : i < 20) (hx : x ∈ [1,2,3])
    (corner' : corner i x = true) :
    1 ≤ sh i (x-1) ∧ sh i (x-1) ≤ 3 ∧
    ∃ j < N k h, D.label j i (x-1) (sh i (x-1)-1) := by
  have lower := D.low_mem ai li
  have iw := D.lowW lower
  have col := (D.fits lower).2
  rw [D.low_idx ai li] at col
  have drop : sh i x < sh i (x-1) := of_decide_eq_true corner'
  simp at hx
  have xc : x-1 < 3 := by omega
  have eq := (col (x-1) xc).trans (shEq li xc).symm
  have ub := (D.col_spec iw (x-1)).1
  let y := sh i (x-1) - 1
  have ht := ((D.col_spec iw (x-1)).2 y).mpr (by unfold y;omega)
  obtain ⟨p,hp,lt,cup,cap⟩ := ht
  obtain ⟨j,lj,aj,rfl⟩ := D.W_onto hp
  have g : D.live j i := ⟨aj,ai,lt⟩
  refine ⟨by omega,by omega,j,coreLt (coreName lj),⟨g,cup⟩,⟨g,cap⟩,?_,?_⟩
  · intro more
    have big : D.hit (D.p i) x y := ⟨D.p j,hp,lt,by
      have m := more.2
      rw [show x-1+1 = x by omega] at m
      exact m,cap⟩
    have tx := (D.cell_bounds lower big).1
    have := ((D.col_spec iw x).2 y).mp big
    rw [col _ tx,← shEq li tx] at this
    unfold y at this
    omega
  intro more
  have hit : D.hit (D.p i) (x-1) (y+1) := ⟨D.p j,hp,lt,cup,more.2⟩
  have := ((D.col_spec iw (x-1)).2 _).mp hit
  unfold y at this
  omega

theorem cornerWitness (t : Tabs k h) (li : i < 20) (hx : x ∈ [1,2,3])
    (hc : corner i x = true) (ai : D.active i) :
    ∃ u ∈ (names k h).filter (fun u =>
        u != i && !(t.L u i).isF && (t.A u i).contains (x, sh i (x-1))),
        reads D (bothL (t.I true u i x) (t.I false u i (sh i (x-1)))) := by
  obtain ⟨py,by',u,bu,lab⟩ := cornerLabel D ai li hx hc
  have lt : i < N k h := lowLt li
  have g := lab.1.1
  have ok := notF D ((rL D t u lt).mpr g)
  have allow := inAllowed D lab
  simp at hx
  rw [show x-1+1 = x by omega,show sh i (x-1)-1+1 = sh i (x-1) by omega] at allow
  refine ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr bu,?_⟩,?_⟩
  · simp [liveNe D g,ok,tabA t _ (small D lt),allow]
  rw [rBoth D (plainI _ _ _ _ _) (plainI _ _ _ _ _),
    rI D t true bu lt (by omega) (by omega),rI D t false bu lt py (by omega)]
  exact ⟨lab.1,lab.2.1⟩

theorem leftIndex {h j r : ℕ} (u : (j,r) ∈ (left h).zipIdx 2) :
    h+20 ≤ j ∧ j < h+25 ∧ r = j-(h+19)+1 := by
  obtain ⟨lo,hi,eq⟩ := List.mem_zipIdx u
  simp [left,upto,leftS] at hi eq
  omega

theorem witnessBlock (t : Tabs k h) : Good D (bWitness t) := by
  rw [bWitness,append,append,append,flat,flat,flat]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    have bi := uptoMem.mp hi
    have ti : i < N k h := coreLt (List.mem_range.mpr bi.2)
    obtain ⟨j,lj,ij⟩ := D.highRank i (decide_eq_true (by omega))
    rw [addGood,hMap]
    refine ⟨j,List.mem_filter.mpr ⟨coreName lj,by simp [liveNe D ij.1]⟩,?_⟩
    exact (rI D t true (coreLt (coreName lj)) ti (by decide : 1 ≤ 4) (by decide)).mpr ij
  · intro i hi
    rw [flat]
    intro x hx
    split
    next hc =>
      rw [addGood,hCons,rNeg,hMap]
      apply imp_iff_not_or.mp
      intro ui
      have li := List.mem_range.mp hi
      exact cornerWitness D t li hx hc ((presentActive D (lowLt li)).mp ui)
    exact empty D
  · rw [addGood,hMap]
    obtain ⟨j,lj,je⟩ := D.specRank (e h) (decide_eq_true (by unfold ContactG.special e; omega))
    have tj : j < N k h := coreLt (coreName lj)
    have te : e h < N k h := by unfold N rightS b;omega
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr tj,?_⟩,?_⟩
    · have co : isCore h j = true := decide_eq_true (by omega)
      simp [isRej,co,liveNe D je.1]
    exact (rI D t true tj te (by decide : 1 ≤ 5) (by decide)).mpr je
  intro i hi
  rw [flat]
  rintro ⟨j,r⟩ u
  have bounds := leftIndex u
  have tj : j < N k h := by unfold N rightS b e;omega
  simp only [addGood,hCons,hNil,rNeg,rPos,valG,or_false,
    rI D t true (coreLt hi) tj (show 1 ≤ r by omega) (by omega)]
  exact imp_iff_not_or.mp (D.lastRank i j (r-1) (decide_eq_true (by omega)))

end ES7.GProof

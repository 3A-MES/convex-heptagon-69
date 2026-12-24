import ES7.GNames

/- Adapted from Ali Uyar, ES7 at 446dcfe6 (MIT, see LICENSE-Uyar.txt). -/
noncomputable section
namespace ES7.ContactG
open Finset Frame

section Segment
variable {z : ℕ} {n i j k : ℕ} (D : ContactG z n)

theorem seg (r : ℕ) (hr : r = 0 ∨ r = (6+z)) :
    Segment D.F D.core (fun x => D.q (r+x)) := by
  refine ⟨fun i hi => D.qMem (by omega),fun i j ij hj => D.mono _ _ (by omega) (by omega),?_⟩
  intro i j k ij jk hk
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

abbrev special (_z n i : ℕ) : Prop := i = n+25

abbrev red (z : ℕ) (n i : ℕ) : Prop :=
  i < n+20 ∨ (n+25 ≤ i ∧ i ≤ n+19+(6+z))

theorem specialRed (h : special z n i) : red z n i := by
  unfold special at h
  unfold red
  omega

theorem specialEnds (h : special z n i) : D.F.Ends true D.R 6 (D.p i) := by
  unfold special at h
  rw [D.tailEq (by omega)]
  rw [show i - (n+19) = 6 by omega]
  exact (mem_endpoints.mp D.first.endpoint).2

theorem specialCap (g : D.live i j) (h : special z n i) : D.I false i j 1 := by
  obtain ⟨x,_,a,_,b,_,d,_,f,hf,p⟩ := D.shared
  have g' : D.F.Path6 true x a b d f (D.p i) := by
    unfold special at h
    rw [D.tailEq (by omega),show i - (n+19) = 6 by omega]
    exact p
  exact ⟨g,inc.next inc.zero (D.Wcore hf) g'.lfg (g'.after D.gp D.avoid (D.inQ g.2.1) g.2.2)⟩

end Segment

section Domain
variable {z : ℕ} {n i j k : ℕ} (D : ContactG z n)

def label (i j x y : ℕ) :=
  D.I true i j x ∧ D.I false i j y ∧ ¬ D.I true i j (x+1) ∧ ¬ D.I false i j (y+1)

abbrev left (n i : ℕ) : Prop := n+20 ≤ i ∧ i < n+25
abbrev right (z : ℕ) (n i : ℕ) : Prop := n+19+(6+z) < i

abbrev allowed (z : ℕ) (n i j x y : ℕ) :=
  x < 5 ∧ y < 4 ∧
  (j < 20 → x < 3 ∧ y < lowColumn j x) ∧
  (j < n+20 → x < 4 ∧ y < 3) ∧
  (special z n j → y < 3) ∧
  (20 ≤ i → j < n+20 → 0 < y) ∧
  (i < 20 → (x < 3 → lowColumn i x ≤ y) ∧ (0 < x → x ≤ 3 ∧ 0 < lowColumn i (x-1)) ∧ y ≤ lowColumn i 0) ∧
  (special z n i → 0 < y) ∧
  (left n i → left n j → i-(n+19) ≤ x ∧ x < j-(n+19)) ∧
  (right z n i → right z n j → i-(n+19+(6+z)) ≤ x ∧ x < j-(n+19+(6+z))) ∧
  (i = n+19+(6+z) → x < j-(n+19+(6+z)))

theorem topI (c : Bool) (i j : ℕ) (u : D.I c i j (if c then 5 else 4)) : False := by
  obtain ⟨g,u⟩ := u
  have h := (u.witness D.coreQ (D.mem g.1) (D.mem g.2.1) g.2.2).1.has
  cases c
  · exact no_six_cap D.avoid D.coreQ h
  exact no_seven D.avoid D.coreQ h

theorem hasLabel (i j : ℕ) (g : D.live i j) :
    ∃ x < 5, ∃ y < 4, D.label i j x y := by
  obtain ⟨x,hx,u,v⟩ := Threshold.last (D.topI true i j) (D.baseI true i j g) (D.downI true i j)
  obtain ⟨y,hy,s,t⟩ := Threshold.last (D.topI false i j) (D.baseI false i j g) (D.downI false i j)
  exact ⟨x,hx,y,hy,u,s,v,t⟩

theorem rank_iff (c : Bool) (i j x y r : ℕ) (h : D.label i j x y) :
    D.I c i j r ↔ r ≤ (if c then x else y) := by
  obtain ⟨_,spec⟩ := Threshold.exact_stop (D.topI c i j) (D.downI c i j)
  rw [spec]
  cases c
  · have a := (spec _).mp h.2.1
    have b := mt (spec _).mpr h.2.2.2
    simp only [Bool.false_eq_true,ite_false]
    omega
  have a := (spec _).mp h.1
  have b := mt (spec _).mpr h.2.2.1
  simp only [ite_true]
  omega

theorem on_segment (i j x y : ℕ) (h : D.label i j x y)
    (r : ℕ) (start : r = 0 ∨ r = (6+z))
    (lo : n+19+r < i) (hi : j ≤ n+24+r) :
    i-(n+19+r) ≤ x ∧ x < j-(n+19+r) := by
  have g := h.1.1
  have ij := D.succ g (by omega)
  have s := D.seg r start
  let a := i-(n+19+r)
  let b := j-(n+19+r)
  have ab : a < b := by unfold a b; omega
  have hb : b ≤ 5 := by unfold b; omega
  have pi : D.p i = D.q (r+a) := by rw [D.tailEq (by omega)]; congr 1; unfold a; omega
  have pj : D.p j = D.q (r+b) := by rw [D.tailEq (by omega)]; congr 1; unfold b; omega
  refine ⟨(D.rank_iff true i j x y a h).mp ⟨g,?_⟩,s.upper D.avoid D.coreQ ab hb ?_⟩
  · rw [pi,pj]
    exact s.incoming ab hb
  rw [← pi,← pj]
  exact h.1.2

theorem low_source (i j x y : ℕ) (h : D.label i j x y) (li : i < 20) :
    (x < 3 → lowColumn i x ≤ y) ∧ (0 < x → x ≤ 3 ∧ 0 < lowColumn i (x-1)) ∧ y ≤ lowColumn i 0 := by
  have g := h.1.1
  have il := D.low_mem g.1 li
  have iw := D.lowW il
  have col := (D.fits il).2
  rw [D.low_idx g.1 li] at col
  refine ⟨?_,?_,?_⟩
  · intro hx
    by_contra! hlt
    rw [← col x hx,← (D.col_spec iw x).2] at hlt
    obtain ⟨u,uw,ui,p,q⟩ := hlt
    rcases turn_cases D.gp true (D.WQ uw) (D.inQ g.1) (D.inQ g.2.1) ui g.2.2 with t | t
    · exact h.2.2.1 ⟨g,p.next (D.Wcore uw) ui t⟩
    exact h.2.2.2 ⟨g,q.next (D.Wcore uw) ui t⟩
  · intro hx
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨u,hu,ui,_,up⟩ := h.1.2
      have hh : D.hit (D.p i) x 0 := ⟨u,D.coreBefore hu iw ui,ui,up,inc.zero⟩
      have lt := (D.cell_bounds il hh).1
      refine ⟨by omega,?_⟩
      change 0 < lowColumn i x
      rw [← col x lt]
      exact ((D.col_spec iw x).2 0).mp hh
  cases y with
  | zero => omega
  | succ y =>
    obtain ⟨u,hu,ui,_,up⟩ := h.2.1.2
    rw [← col _ (by decide)]
    exact ((D.col_spec iw 0).2 y).mp ⟨u,D.coreBefore hu iw ui,ui,inc.zero,up⟩

theorem valid (i j x y : ℕ) (h : D.label i j x y) : allowed z n i j x y := by
  have g := h.1.1
  have noX (r : ℕ) (no : ¬ D.F.inc D.core true r (D.p i) (D.p j)) : x < r := by
    by_contra! e
    exact no ((D.rank_iff true i j x y r h).mpr e).2
  have noY (r : ℕ) (no : ¬ D.F.inc D.core false r (D.p i) (D.p j)) : y < r := by
    by_contra! e
    exact no ((D.rank_iff false i j x y r h).mpr e).2
  have xy : x < 5 := noX 5 (fun t => D.topI true i j ⟨g,t⟩)
  have yy : y < 4 := noY 4 (fun t => D.topI false i j ⟨g,t⟩)
  refine ⟨xy,yy,?_,?_,?_,?_,D.low_source i j x y h,?_,?_,?_,?_⟩
  · intro lj
    have jl := D.low_mem g.2.1 lj
    have jw := D.lowW jl
    have iw := D.W_mem g.1 (D.prev g (by omega))
    have xr := noX 3 (D.no_high iw jl g.2.2)
    have val := ((D.col_spec jw x).2 y).mp ⟨D.p i,iw,g.2.2,h.1.2,h.2.1.2⟩
    rw [(D.fits jl).2 x xr,D.low_idx g.2.1 lj] at val
    exact ⟨xr,val⟩
  · intro lj
    have iw := D.W_mem g.1 (D.prev g lj)
    have jw := D.W_mem g.2.1 lj
    exact ⟨noX 4 (D.no_r4 iw jw g.2.2),noY 3 (D.no_three iw jw g.2.2)⟩
  · intro sj
    apply noY 3
    intro inc'
    exact D.w.no_cap_end D.gp D.avoid _ (D.inR g.2.1 (specialRed sj))
      ((inc'.witness D.coreQ (D.mem g.1) (D.mem g.2.1) g.2.2).1.mono D.coreQ)
  · intro hi hj
    exact (D.rank_iff false i j x y 1 h).mp ⟨g,D.high_edge hi g hj⟩
  · intro si
    exact (D.rank_iff false i j x y 1 h).mp (D.specialCap g si)
  · intro il jl
    have ⟨_,_⟩ := il
    have ⟨_,_⟩ := jl
    exact D.on_segment _ _ _ _ h 0 (.inl rfl) (by omega) (by omega)
  · intro ir _
    have jr := D.range g.2.1
    exact D.on_segment _ _ _ _ h ((6+z)) (.inr rfl) ir jr
  intro eq
  have ij := D.succ g (by omega)
  have jr := D.range g.2.1
  have s := D.seg ((6+z)) (.inr rfl)
  apply s.upper D.avoid D.coreQ (i := 0) (by omega) (by omega)
  have t := h.1.2
  rw [D.tailEq (by omega : n+20 ≤ i), D.tailEq (by omega : n+20 ≤ j),
    show i-(n+19) = (6+z)+0 by omega,
    show j-(n+19) = (6+z) + (j-(n+19+(6+z))) by omega] at t
  exact t

end Domain

section Extended
variable {z : ℕ} {n i j k : ℕ} (D : ContactG z n)

/-- An outgoing cap can end with one further step outside the selection
if the last selected point is rejected. -/
def O : ℕ → ℕ → ℕ → Prop
  | i,j,0 => D.live i j
  | i,j,r+1 => D.live i j ∧ ((r = 0 ∧ red z n j) ∨ ∃ k, O j k r ∧ ¬ D.T i j k)
termination_by _ _ r => r
decreasing_by omega

theorem liveO (i j r : ℕ) (u : D.O i j r) : D.live i j := by
  cases r
  · rwa [O] at u
  rw [O] at u
  exact u.1

theorem baseO (i j : ℕ) (h : D.live i j) : D.O i j 0 := by rwa [O]
theorem redO (i j : ℕ) (g : decide (red z n j) = true) (h : D.live i j) : D.O i j 1 := by
  rw [O]
  exact ⟨h,.inl ⟨rfl,of_decide_eq_true g⟩⟩

theorem growO (i j k r : ℕ) (u : D.O j k r) (g : D.live i j) (t : ¬ D.T i j k) : D.O i j (r+1) := by
  rw [O]
  exact ⟨g,.inr ⟨k,u,t⟩⟩

theorem downO (i j r : ℕ) (u : D.O i j (r+1)) : D.O i j r := by
  induction r generalizing i j with
  | zero => exact D.baseO _ _ (D.liveO _ _ _ u)
  | succ r ih =>
    rw [O] at u
    obtain ⟨g,⟨h,_⟩ | ⟨k,h,t⟩⟩ := u
    · omega
    exact D.growO _ _ _ _ (ih _ _ h) g t

theorem realO (i j r : ℕ) (u : D.O i j r) : D.F.out D.F.Q false r (D.p i) (D.p j) := by
  induction r generalizing i j with
  | zero => exact out.zero
  | succ r ih =>
    rw [O] at u
    obtain ⟨g,⟨rfl,h⟩ | ⟨k,h,t⟩⟩ := u
    · obtain ⟨q,hq,jq,neg⟩ := D.w.no_prepend D.gp D.avoid (D.inR g.2.1 h) (D.inQ g.1) g.2.2
      exact out.next out.zero (D.w.bal.1 hq) jq neg
    have z := D.liveO _ _ _ h
    exact (ih _ _ h).next (D.inQ z.2.1) z.2.2 (D.read false g z t)

theorem limit (i j r s : ℕ) (g : decide (r+s = 4) = true)
    (u : D.I false i j r) (v : D.O i j s) : False := by
  have hh := glue (u.2.widen D.coreQ) (D.realO _ _ _ v) Subset.rfl
    (D.inQ u.1.1) (D.inQ u.1.2.1) u.1.2.2
  rw [of_decide_eq_true g] at hh
  exact no_six_cap D.avoid Subset.rfl hh

theorem capStops (high : 20 ≤ i) (hi : i < n+20) (red' : red z n j)
    (g : D.live i j) (out' : D.F.out D.F.Q false 3 (D.p i) (D.p j)) : False := by
  have im := D.high_mem high hi
  obtain ⟨V,vs,t,tk,vl,vc,span⟩ := D.w.retained (D.sub (mem_high.mp im).1)
  obtain ⟨J,js,jl,jc,ij,jj,first⟩ := (out'.witness Subset.rfl (D.inQ g.1) (D.inQ g.2.1) g.2.2).2
  exact bridge D.gp D.avoid ((mem_high.mp im).2.mono D.WQ)
    (Subset.trans vs (insert_subset (D.inQ g.1) D.w.bal.1)) vl vc span js jl jc ij jj g.2.2 first
    (fun e => disjoint_left.mp D.w.disj tk (e ▸ D.inR g.2.1 red'))

theorem lateO (i j r : ℕ) (u : D.O i j r) (h : right z n j) : j + r ≤ n+24+(6+z) := by
  induction r generalizing i j with
  | zero => exact D.range (D.liveO _ _ _ u).2.1
  | succ r ih =>
    rw [O] at u
    unfold right at h
    obtain ⟨_,⟨_,bad⟩ | ⟨k,v,_⟩⟩ := u
    · unfold red at bad
      omega
    have lt := D.succ (D.liveO _ _ _ v) (by omega)
    have le := ih _ _ v (show n+19+(6+z) < k by omega)
    omega

theorem absentO (i j r : ℕ)
    (g : decide (r = 4 ∨ (special z n i ∧ r ≥ 2) ∨
      (20 ≤ i ∧ i < n+20 ∧ red z n j ∧ r = 3) ∨ (right z n j ∧ n+24+(6+z) < j+r)) = true)
    (u : D.O i j r) : False := by
  have ij := D.liveO _ _ _ u
  rcases of_decide_eq_true g with rfl | ⟨s,h⟩ | ⟨lo,hi,rj,rfl⟩ | ⟨late,gt⟩
  · exact D.limit i j 0 4 rfl (D.baseI _ _ _ ij) u
  · have u' : D.O i j 2 := by
      have dec : ∀ l, D.O i j l → 2 ≤ l → D.O i j 2 := by
        intro l v le
        induction le with
        | refl => exact v
        | step _ ih => exact ih (D.downO _ _ _ v)
      exact dec r u h
    exact D.w.no_start_four D.gp D.avoid (D.specialEnds s)
      ((D.realO _ _ _ u').witness Subset.rfl (D.inQ ij.1) (D.inQ ij.2.1) ij.2.2).1
  · exact D.capStops lo hi rj ij (D.realO _ _ _ u)
  exact gt.not_ge (D.lateO _ _ _ u late)

end Extended

section Pivots
variable {z : ℕ} {n i j k l : ℕ} (D : ContactG z n)

/-- A finite family of pairwise comparable sets has a greatest member. -/
private theorem strongest (P : ℕ → Prop) (A : ℕ → ℕ → Prop)
    (bound : ∀ i, P i → i < l) (non : ∃ i, P i)
    (cmp : ∀ i j, P i → P j → i < j →
      (∀ k, A i k → A j k) ∨ (∀ k, A j k → A i k)) :
    ∃ i, P i ∧ ∀ j, P j → ∀ k, A j k → A i k := by
  classical
  have cmp' : ∀ i j, P i → P j → (∀ k, A i k → A j k) ∨ (∀ k, A j k → A i k) := by
    intro i j hi hj
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact cmp i j hi hj lt
    · exact .inl fun _ h => h
    exact (cmp j i hj hi lt).symm
  have go : ∀ T : Finset ℕ, (∀ i ∈ T, P i) → T.Nonempty →
      ∃ i ∈ T, ∀ j ∈ T, ∀ k, A j k → A i k := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T _ ih =>
      intro sub _
      have sx := sub x (mem_insert_self _ _)
      rcases T.eq_empty_or_nonempty with rfl | ne
      · exact ⟨x,by simp,by simp⟩
      obtain ⟨y,hy,best⟩ := ih (fun _ h => sub _ (mem_insert_of_mem h)) ne
      rcases cmp' x y sx (sub y (mem_insert_of_mem hy)) with first | last
      · refine ⟨y,mem_insert_of_mem hy,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | jt
        · exact first
        exact best j jt
      refine ⟨x,mem_insert_self _ _,?_⟩
      intro j hj k hk
      rcases mem_insert.mp hj with rfl | jt
      · exact hk
      exact last k (best j jt k hk)
  obtain ⟨i,hi⟩ := non
  have mem : ∀ j, P j → j ∈ (Finset.range l).filter P :=
    fun j hj => mem_filter.mpr ⟨mem_range.mpr (bound j hj),hj⟩
  obtain ⟨u,hu,good⟩ := go _ (fun _ h => (mem_filter.mp h).2) ⟨i,mem i hi⟩
  exact ⟨u,(mem_filter.mp hu).2,fun j hj => good j (mem j hj)⟩

def pivot (c : Bool) (j r i : ℕ) :=
  D.I c i j r ∧ ∀ k, D.I c j k (r+1) → D.sign c i j k
def down (j r k : ℕ) :=
  D.O j k r ∧ ∀ i, D.O i j (r+1) → (r = 0 → ¬ red z n j) → ¬ D.T i j k

theorem pivotI (c : Bool) (j r i : ℕ) (u : D.pivot c j r i) : D.I c i j r := u.1
theorem pivotT (c : Bool) (j r i k : ℕ) (u : D.pivot c j r i) (v : D.I c j k (r+1)) :
    D.sign c i j k := u.2 k v
theorem downRank (j r k : ℕ) (u : D.down j r k) : D.O j k r := u.1
theorem downTurn (j r k i : ℕ) (g : decide (r = 0 → ¬ red z n j) = true)
    (u : D.down j r k) (v : D.O i j (r+1)) : ¬ D.T i j k :=
  u.2 i v (of_decide_eq_true g)

private theorem compareIn (c : Bool) (g : D.live i j) (h : D.live l j) (il : D.p i < D.p l) :
    (∀ k, D.live j k → D.sign c i j k → D.sign c l j k) ∨
    (∀ k, D.live j k → D.sign c l j k → D.sign c i j k) := by
  rcases turn_cases D.gp c (D.inQ g.1) (D.inQ h.1) (D.inQ h.2.1) il h.2.2 with pos | neg
  · right
    intro k b t
    exact D.write c g b (join (D.inQ g.1) (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1)
      il h.2.2 b.2.2 pos (D.read c h b t)).2
  left
  intro k b t
  rcases turn_cases D.gp c (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1) h.2.2 b.2.2 with p | q
  · exact D.write c h b p
  exact ((D.read c g b t).flip (join (D.inQ g.1) (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1)
    il h.2.2 b.2.2 neg q).2).elim

private theorem compareOut (g : D.live j k) (h : D.live j l) (kl : D.p k < D.p l) :
    (∀ i, D.live i j → ¬ D.T i j k → ¬ D.T i j l) ∨
    (∀ i, D.live i j → ¬ D.T i j l → ¬ D.T i j k) := by
  rcases turn_cases D.gp false (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1) g.2.2 kl with pos | neg
  · left
    intro i b t
    exact D.write false b h (join (D.inQ b.1) (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1)
      b.2.2 g.2.2 kl (D.read false b g t) pos).1
  right
  intro i b t u
  exact t (D.write true b h (join (D.inQ b.1) (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1)
    b.2.2 g.2.2 kl (D.read true b g u) neg).1)

theorem attainable (c : Bool) (j k r : ℕ) (u : D.I c j k (r+1)) :
    ∃ i, D.I c i j r ∧ D.sign c i j k := by
  obtain ⟨g,x,hx,xj,t,h⟩ := u
  obtain ⟨i,_,ai,eq⟩ := D.onto hx
  rw [← eq] at t h xj
  have ij : D.live i j := ⟨ai,g.1,xj⟩
  exact ⟨i,⟨ij,h⟩,D.write c ij g t⟩

theorem choosePivot (c : Bool) (j r : ℕ) (h : ∃ i, D.I c i j r) :
    ∃ i < n+25+(6+z), D.pivot c j r i := by
  let A := fun i k => D.live j k ∧ D.sign c i j k
  have bound : ∀ i, D.I c i j r → i < n+25+(6+z) := by
    intro i u
    have := D.range u.1.1
    omega
  have cmp : ∀ i l, D.I c i j r → D.I c l j r → i < l →
      (∀ k, A i k → A l k) ∨ (∀ k, A l k → A i k) := by
    intro i l u v il
    rcases lt_trichotomy (D.p i) (D.p l) with lt | eq | gt
    · exact (D.compareIn c u.1 v.1 lt).imp (fun f k a => ⟨a.1,f k a.1 a.2⟩)
        (fun f k a => ⟨a.1,f k a.1 a.2⟩)
    · exact (il.ne (D.inj u.1.1 v.1.1 eq)).elim
    exact (D.compareIn c v.1 u.1 gt).symm.imp (fun f k a => ⟨a.1,f k a.1 a.2⟩)
      (fun f k a => ⟨a.1,f k a.1 a.2⟩)
  obtain ⟨i,hi,good⟩ := strongest _ A bound h cmp
  refine ⟨i,bound i hi,hi,?_⟩
  intro k u
  obtain ⟨l,v,t⟩ := D.attainable _ _ _ _ u
  exact (good l v k ⟨u.1,t⟩).2

theorem succO (j r i : ℕ) (h : D.O i j (r+1)) (ok : r = 0 → ¬ red z n j) :
    ∃ k, D.O j k r ∧ ¬ D.T i j k := by
  rw [O] at h
  exact h.2.resolve_left (fun bad => ok bad.1 bad.2)

theorem chooseDown (j r i : ℕ) (g : decide (r = 0 → ¬ red z n j) = true) (h : D.O i j (r+1)) :
    ∃ k < n+25+(6+z), D.down j r k := by
  let A := fun k i => D.live i j ∧ ¬ D.T i j k
  have bound : ∀ k, D.O j k r → k < n+25+(6+z) := by
    intro k u
    have := D.range (D.liveO _ _ _ u).2.1
    omega
  have cmp : ∀ k l, D.O j k r → D.O j l r → k < l →
      (∀ i, A k i → A l i) ∨ (∀ i, A l i → A k i) := by
    intro k l u v kl
    have a := D.liveO _ _ _ u
    have b := D.liveO _ _ _ v
    rcases lt_trichotomy (D.p k) (D.p l) with lt | eq | gt
    · exact (D.compareOut a b lt).imp (fun f i e => ⟨e.1,f i e.1 e.2⟩)
        (fun f i e => ⟨e.1,f i e.1 e.2⟩)
    · exact (kl.ne (D.inj a.2.1 b.2.1 eq)).elim
    exact (D.compareOut b a gt).symm.imp (fun f i e => ⟨e.1,f i e.1 e.2⟩)
      (fun f i e => ⟨e.1,f i e.1 e.2⟩)
  obtain ⟨l,u,_⟩ := D.succO _ _ _ h (of_decide_eq_true g)
  obtain ⟨k,hk,good⟩ := strongest _ A bound ⟨l,u⟩ cmp
  refine ⟨k,bound k hk,hk,?_⟩
  intro i v ok
  obtain ⟨l,w,t⟩ := D.succO _ _ _ v ok
  exact (good l w i ⟨D.liveO _ _ _ v,t⟩).2

end Pivots

section Edges
variable {z : ℕ} {n i j k l : ℕ} (D : ContactG z n)

theorem tailLive (i j : ℕ) (g : decide (n+20 ≤ i ∧ i < j ∧ j ≤ n+24+(6+z)) = true) :
    D.live i j := by
  obtain ⟨hi,ij,hj⟩ := of_decide_eq_true g
  have act : D.active j := .inr ⟨by omega,hj⟩
  exact ⟨.inr ⟨by omega,by omega⟩,act,D.tail_lt hi ij act⟩

theorem tailT (i j k : ℕ)
    (g : decide (n+20 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n+24+(6+z) ∧
      (k < n+25 ∨ n+19+(6+z) ≤ i)) = true) : D.T i j k := by
  obtain ⟨hi,ij,jk,hk,h⟩ := of_decide_eq_true g
  have a : D.active j := .inr ⟨by omega,by omega⟩
  have b : D.active k := .inr ⟨by omega,hk⟩
  rw [D.orient (show D.earlier i j from D.tail_lt hi ij a)
    (show D.earlier j k from D.tail_lt (by omega) jk b),D.tailEq hi,D.tailEq (by omega),D.tailEq (by omega)]
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem lastExists : ∃ i < n+20, D.lastAt i := by
  obtain ⟨i,hi,ai,pi⟩ := D.W_onto D.last
  exact ⟨i,hi,ai,hi,pi⟩

theorem lastUsed (i : ℕ) (g : decide (i < 20) = true) (h : D.lastAt i) : i ∈ D.names :=
  D.lowActive h.1 (of_decide_eq_true g)

theorem lastNo (i j : ℕ) (g : decide (j < n+20) = true) (h : D.lastAt i) (l : D.live i j) :
    False := (lt_of_eq_of_lt h.2.2.symm l.2.2).not_ge (D.mx _ (D.W_mem l.2.1 (of_decide_eq_true g)))

theorem lastEdge (h : D.lastAt i) (lo : n+20 ≤ j) (hi : j ≤ n+24+(6+z)) : D.live i j := by
  have a : D.active j := .inr ⟨by omega,hi⟩
  exact ⟨h.1,a,h.2.2.trans_lt (D.later a lo)⟩

theorem lastT (i j k : ℕ) (g : decide (n+20 ≤ j ∧ j < k ∧ k < n+25) = true) (h : D.lastAt i) :
    D.T i j k := by
  obtain ⟨lj,jk,hk⟩ := of_decide_eq_true g
  have e := D.lastEdge h lj (by omega)
  have f := D.lastEdge h (show n+20 ≤ k by omega) (by omega)
  rw [D.orient e.2.2 (show D.earlier j k from D.tail_lt lj jk f.2.1),
    h.2.2,D.tailEq lj,D.tailEq (by omega)]
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem fallT (i j k : ℕ)
    (g : decide (j = n+25 ∧ j < k ∧ k ≤ n+24+(6+z)) = true) (h : D.lastAt i) :
    ¬ D.T i j k := by
  obtain ⟨rfl,jk,hk⟩ := of_decide_eq_true g
  have e := D.lastEdge h (show n+20 ≤ n+25 by omega) (by omega)
  have f := D.lastEdge h (show n+20 ≤ k by omega) hk
  have lt := D.tail_lt (show n+20 ≤ n+25 by omega) jk f.2.1
  rw [D.orient e.2.2 (show D.earlier _ _ from lt),h.2.2,
    show D.p (n+25) = D.q 6 from D.qEq (i := 6) (by decide)]
  rw [show D.p (n+25) = D.q 6 from D.qEq (i := 6) (by decide)] at lt
  exact fun t => t.flip (D.fall _ (D.inQ f.2.1) lt)

theorem lastRank (i j r : ℕ)
    (g : decide (n+20 ≤ j ∧ j < n+25 ∧ r = j-(n+19)) = true)
    (h : D.lastAt i) (u : D.I true i j r) : False := by
  obtain ⟨lo,hi,rfl⟩ := of_decide_eq_true g
  have rank := u.2
  rw [h.2.2,D.tailEq lo] at rank
  have b := D.seg 0 (.inl rfl)
  have lt := b.upper D.avoid D.coreQ (i := 0) (j := j-(n+19)) (r := j-(n+19))
    (by omega) (by omega) (by simpa using rank)
  exact lt.false

abbrev keptId (z : ℕ) (n i : ℕ) :=
  ((n+20 ≤ i ∧ i < n+25) ∨ n+19+(6+z) < i) ∧ i ≤ n+24+(6+z)

theorem keptActive (h : keptId z n i) : D.active i := by
  unfold keptId at h
  exact .inr ⟨by omega,h.2⟩

theorem keptEdge (a : keptId z n i) (b : keptId z n j) (lt : i < j) : D.live i j := by
  have ai := D.keptActive a
  have aj := D.keptActive b
  unfold keptId at a
  exact ⟨ai,aj,D.tail_lt (by omega) lt aj⟩

set_option synthInstance.maxSize 2048 in
theorem kept6 (a b d e f g : ℕ)
    (h : decide (keptId z n a ∧ keptId z n b ∧ keptId z n d ∧ keptId z n e ∧
      keptId z n f ∧ keptId z n g ∧ a < b ∧ b < d ∧ d < e ∧ e < f ∧ f < g) = true)
    (u : D.T a b d) (v : D.T b d e) (x : D.T d e f) (y : D.T e f g) : False := by
  obtain ⟨ha,hb,hd,he,hf,hg,ab,bd,de,ef,fg⟩ := of_decide_eq_true h
  have l1 := D.keptEdge ha hb ab
  have l2 := D.keptEdge hb hd bd
  have l3 := D.keptEdge hd he de
  have l4 := D.keptEdge he hf ef
  have l5 := D.keptEdge hf hg fg
  have p : D.F.Path6 true (D.p a) (D.p b) (D.p d) (D.p e) (D.p f) (D.p g) :=
    ⟨D.inQ l1.1,D.inQ l2.1,D.inQ l3.1,D.inQ l4.1,D.inQ l5.1,D.inQ l5.2.1,
      l1.2.2,l2.2.2,l3.2.2,l4.2.2,l5.2.2,D.read true l1 l2 u,D.read true l2 l3 v,
      D.read true l3 l4 x,D.read true l4 l5 y⟩
  exact D.w.bal.2 true (p.toEnd (D.inK l1.1 ha.1) (D.inK l2.1 hb.1) (D.inK l3.1 hd.1)
    (D.inK l4.1 he.1) (D.inK l5.1 hf.1) (D.inK l5.2.1 hg.1)).has

theorem highRank (j : ℕ) (g : decide (20 ≤ j ∧ j < n+20) = true) :
    ∃ i < n+20, D.I true i j 3 := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true g
  obtain ⟨U,sub,sz,ch,ju,mx⟩ := (mem_high.mp (D.high_mem lo hi)).2
  obtain ⟨x,a,b,d,e,p,rfl⟩ := unpack5 (Subset.trans sub D.WQ) sz ch
  have eq := (p.span.2.2 _ ju).2.antisymm (mx _ p.span.2.1)
  subst e
  obtain ⟨i,li,ai,pi⟩ := D.W_onto (sub (show d ∈ ({x,a,b,d,D.p j} : Finset ℝ) by simp))
  have mem : ∀ t ∈ ({x,a,b,d,D.p j} : Finset ℝ), t ∈ D.core := fun _ h => D.Wcore (sub h)
  refine ⟨i,li,⟨ai,.inr ⟨lo,by omega⟩,pi.trans_lt p.lef⟩,?_⟩
  rw [pi]
  exact ((inc.zero.next (mem x (by simp)) p.lab p.tabd).next (mem a (by simp)) p.lbd p.tbde).next
    (mem b (by simp)) p.lde p.tdef

theorem specRank (j : ℕ) (g : decide (special z n j) = true) :
    ∃ i < n+20, D.I true i j 4 := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,f,hf,p⟩ := D.shared
  obtain ⟨i,li,ai,pi⟩ := D.W_onto hf
  have sp := of_decide_eq_true g
  unfold special at sp
  have path : D.F.Path6 true x a b d f (D.p j) := by
    rw [D.tailEq (by omega)]
    rw [show j - (n+19) = 6 by omega]
    exact p
  refine ⟨i,li,⟨ai,.inr ⟨by omega,by omega⟩,pi.trans_lt path.lfg⟩,?_⟩
  rw [pi]
  exact (((inc.zero.next (D.Wcore hx) p.lab p.tabd).next (D.Wcore ha) p.lbd p.tbde).next
    (D.Wcore hb) p.lde p.tdef).next (D.Wcore hd) p.lef path.tefg

end Edges

section Saturated
variable {z : ℕ} {n i j k : ℕ} (D : ContactG z n)

private theorem full (cnt : (23-z) - n = 20) : D.names = Finset.range 20 := by
  apply eq_of_subset_of_card_le (fun _ h => mem_range.mpr (D.below h))
  rw [card_range,D.names_card,cnt]

private theorem forcedLow (cnt : (23-z) - n = 20) (i j : ℕ)
    (g : decide (i < j ∧ j < 20 ∧ lowColumn i 0 ≤ lowColumn j 0 ∧
      lowColumn i 1 ≤ lowColumn j 1 ∧ lowColumn i 2 ≤ lowColumn j 2) = true) :
    D.live i j := by
  obtain ⟨ij,hj,h⟩ := of_decide_eq_true g
  have act : ∀ t, t < 20 → D.active t :=
    fun t ht => .inl (by rw [D.full cnt]; exact mem_range.mpr ht)
  exact ⟨act i (by omega),act j hj,D.forced i j (decide_eq_true ⟨ij,.inr (.inl ⟨hj,h⟩)⟩)
    (act i (by omega)) (act j hj)⟩

private theorem fixedLabel (c : Bool) (i j : ℕ) (g : D.live i j)
    (t : decide (i < 20 ∧ j < 20 ∧ ∀ x y : Fin 3,
      lowColumn i x ≤ y.val → y.val < lowColumn j x → 2 ≤ (if c then x.val else y.val)) = true) :
    D.I c i j 2 := by
  obtain ⟨li,lj,check⟩ := of_decide_eq_true t
  obtain ⟨x,_,y,_,h⟩ := D.hasLabel _ _ g
  obtain ⟨_,_,a,b,_,_,f,_⟩ := D.valid i j x y h
  have hx := (a lj).1
  have hy := (b (by omega)).2
  exact (D.rank_iff c i j x y 2 h).mpr (check ⟨x,hx⟩ ⟨y,hy⟩ ((f li).1 hx) (a lj).2)

private theorem lowOpp (c : Bool) (i j k : ℕ) (e : D.I c i j 2) (f : D.live j k)
    (lk : k < 20) : D.F.turn (!c) (D.p i) (D.p j) (D.p k) := by
  rcases turn_cases D.gp c (D.inQ e.1.1) (D.inQ f.1) (D.inQ f.2.1) e.1.2.2 f.2.2 with pos | neg
  · have u := e.2.next (D.mem e.1.1) e.1.2.2 pos
    have kl := D.low_mem f.2.1 lk
    have jw := D.W_mem f.1 (D.prev f (by omega))
    cases c
    · exact (D.no_three jw (D.lowW kl) f.2.2 u).elim
    exact (D.no_high jw kl f.2.2 u).elim
  exact neg

set_option maxHeartbeats 1000000 in
private theorem saturated (cnt : (23-z) - n = 20) (eq : D.p 19 = D.q 0) : False := by
  have ab := D.forcedLow cnt 8 10 (by decide)
  have bc := D.forcedLow cnt 10 13 (by decide)
  have cv := D.forcedLow cnt 13 19 (by decide)
  have ah := D.forcedLow cnt 8 12 (by decide)
  have hd := D.forcedLow cnt 12 15 (by decide)
  have de := D.forcedLow cnt 15 17 (by decide)
  have ef := D.forcedLow cnt 17 18 (by decide)
  have fv := D.forcedLow cnt 18 19 (by decide)
  have abc := D.lowOpp true 8 10 13 (D.fixedLabel true 8 10 ab (by decide)) bc (by decide)
  have bcv := D.lowOpp true 10 13 19 (D.fixedLabel true 10 13 bc (by decide)) cv (by decide)
  have def' := D.lowOpp true 15 17 18 (D.fixedLabel true 15 17 de (by decide)) ef (by decide)
  have efv := D.lowOpp true 17 18 19 (D.fixedLabel true 17 18 ef (by decide)) fv (by decide)
  have ahd := D.lowOpp false 8 12 15 (D.fixedLabel false 8 12 ah (by decide)) hd (by decide)
  have hd' := D.fixedLabel false 12 15 hd (by decide)
  have fv' := D.fixedLabel true 18 19 fv (by decide)
  have seg := D.seg 0 (.inl rfl)
  have qm (i : ℕ) (h : i ≤ 5) : D.q i ∈ D.core := D.qMem (by omega)
  have qq (i : ℕ) (h : i ≤ 5) : D.q i ∈ D.F.Q := D.coreQ (qm i h)
  have lt (i j : ℕ) (l : i < j) (h : j ≤ 5) : D.q i < D.q j := D.mono _ _ l (by omega)
  have cup (i j k : ℕ) (l : i < j) (m : j < k) (h : k ≤ 5) :
      D.F.turn true (D.q i) (D.q j) (D.q k) :=
    D.cups _ _ _ l m (by omega) (.inl h)
  have v1 := eq.trans_lt (lt 0 1 (by decide) (by decide))
  have v3 := eq.trans_lt (lt 0 3 (by decide) (by decide))
  have cv1 : D.F.turn false (D.p 13) (D.p 19) (D.q 1) := by
    rcases turn_cases D.gp true (D.inQ cv.1) (D.inQ cv.2.1) (qq 1 (by decide)) cv.2.2 v1 with u | t
    · have h := inc.next inc.zero (D.mem cv.1) cv.2.2 u
      rw [eq] at h
      have hh := glue h (seg.outgoing (i := 0) (j := 1) (by decide) (by decide)) D.coreQ
        (qm 0 (by decide)) (qm 1 (by decide)) (lt 0 1 (by decide) (by decide))
      exact (no_seven D.avoid D.coreQ hh).elim
    exact t
  have fv3 : D.F.turn false (D.p 18) (D.p 19) (D.q 3) := by
    rcases turn_cases D.gp true (D.inQ fv.1) (D.inQ fv.2.1) (qq 3 (by decide)) fv.2.2 v3 with u | t
    · have h := fv'.2.next (D.mem fv.1) fv.2.2 u
      rw [eq] at h
      have v := h.next (qm 0 (by decide)) (lt 0 3 (by decide) (by decide)) (cup 0 3 4 (by decide) (by decide) (by decide))
      have hh := v.next (qm 3 (by decide)) (lt 3 4 (by decide) (by decide)) (cup 3 4 5 (by decide) (by decide) (by decide))
      exact (no_seven D.avoid D.coreQ (hh.witness D.coreQ (qm 4 (by decide)) (qm 5 (by decide))
        (lt 4 5 (by decide) (by decide))).1.has).elim
    exact t
  have d1 := (D.trans _ _ _ de (D.trans _ _ _ ef fv)).2.2
  have dq : D.p 15 < D.q 1 := lt_trans d1 v1
  have hd1 : D.F.turn false (D.p 12) (D.p 15) (D.q 1) := by
    rcases turn_cases D.gp true (D.inQ hd.1) (D.inQ hd.2.1) (qq 1 (by decide)) hd.2.2 dq with u | t
    · exact (clash54 D.avoid
        (show D.F.Path5 false (D.p 8) (D.p 10) (D.p 13) (D.p 19) (D.q 1) from
          ⟨D.inQ ab.1,D.inQ bc.1,D.inQ cv.1,D.inQ cv.2.1,qq 1 (by decide),ab.2.2,bc.2.2,cv.2.2,v1,abc,bcv,cv1⟩)
        (show D.F.Path4 true (D.p 8) (D.p 12) (D.p 15) (D.q 1) from
          ⟨D.inQ ah.1,D.inQ hd.1,D.inQ hd.2.1,qq 1 (by decide),ah.2.2,hd.2.2,dq,ahd,u⟩)).elim
    exact t
  have l12 := lt 1 2 (by decide) (by decide)
  have l23 := lt 2 3 (by decide) (by decide)
  have d12 : D.F.turn false (D.p 15) (D.q 1) (D.q 2) := by
    rcases turn_cases D.gp true (D.inQ de.1) (qq 1 (by decide)) (qq 2 (by decide)) dq l12 with u | t
    · exact (clash54 D.avoid
        (show D.F.Path5 false (D.p 15) (D.p 17) (D.p 18) (D.p 19) (D.q 3) from
          ⟨D.inQ de.1,D.inQ ef.1,D.inQ fv.1,D.inQ fv.2.1,qq 3 (by decide),de.2.2,ef.2.2,fv.2.2,v3,def',efv,fv3⟩)
        (show D.F.Path4 true (D.p 15) (D.q 1) (D.q 2) (D.q 3) from
          ⟨D.inQ de.1,qq 1 (by decide),qq 2 (by decide),qq 3 (by decide),dq,l12,l23,u,
           cup 1 2 3 (by decide) (by decide) (by decide)⟩)).elim
    exact t
  have fin := (hd'.2.next (D.mem hd.1) hd.2.2 hd1).next (D.mem hd.2.1) dq d12
  exact no_six_cap D.avoid D.coreQ (fin.witness D.coreQ (qm 1 (by decide)) (qm 2 (by decide)) l12).1.has

theorem noLowLast (i : ℕ) (g : decide ((23-z) - n = 20 ∧ i < 20) = true)
    (h : D.lastAt i) : False := by
  obtain ⟨cnt,hi⟩ := of_decide_eq_true g
  rcases (show i ≤ 19 by omega).eq_or_lt with rfl | lt
  · exact D.saturated cnt h.2.2
  have all : ∀ x : Fin 19, decide (x.val < 19 ∧ 19 < 20 ∧ lowColumn x 0 ≤ lowColumn 19 0 ∧
      lowColumn x 1 ≤ lowColumn 19 1 ∧ lowColumn x 2 ≤ lowColumn 19 2) = true := by decide +kernel
  exact D.lastNo i 19 (by apply decide_eq_true; omega) h (D.forcedLow cnt i 19 (all ⟨i,lt⟩))

end Saturated

section Logic
variable {z : ℕ} {n : ℕ} (D : ContactG z n)

theorem pivotCont (c : Bool) (j r k : ℕ) (u : D.I c j k (r+1)) :
    ∃ i < n+25+(6+z), D.pivot c j r i := by
  obtain ⟨i,h,_⟩ := D.attainable _ _ _ _ u
  exact D.choosePivot c j r ⟨i,h⟩

private theorem shorten (i j r s : ℕ) (h : r ≤ s) (u : D.I true i j s) : D.I true i j r := by
  obtain ⟨x,_,y,_,l⟩ := D.hasLabel i j u.1
  exact (D.rank_iff true i j x y r l).mpr (h.trans ((D.rank_iff true i j x y s l).mp u))

theorem pivotInit (c : Bool) (j r : ℕ) (guard : decide
    ((j < 20 ∧ (if c then r < 3 ∧ 0 < lowColumn j r else r < lowColumn j 0)) ∨
     (c = true ∧ 20 ≤ j ∧ j < n+20 ∧ r ≤ 3) ∨ (c = true ∧ special z n j ∧ r ≤ 4)) = true)
    (hj : D.active j) : ∃ i < n+25+(6+z), D.pivot c j r i := by
  apply D.choosePivot
  rcases of_decide_eq_true guard with ⟨lj,h⟩ | ⟨rfl,lo,hi,b⟩ | ⟨rfl,sp,b⟩
  · have jl := D.low_mem hj lj
    have jw := D.lowW jl
    have col := (D.fits jl).2
    rw [D.low_idx hj lj] at col
    cases c
    · obtain ⟨x,hx,xj,_,q⟩ := ((D.col_spec jw 0).2 r).mpr (by rw [col _ (by decide)]; exact h)
      obtain ⟨i,_,ai,eq⟩ := D.W_onto hx
      exact ⟨i,⟨ai,hj,eq.trans_lt xj⟩,by rw [eq]; exact q⟩
    change r < 3 ∧ 0 < lowColumn j r at h
    obtain ⟨x,hx,xj,p,_⟩ := ((D.col_spec jw r).2 0).mpr (by rw [col _ h.1]; exact h.2)
    obtain ⟨i,_,ai,eq⟩ := D.W_onto hx
    exact ⟨i,⟨ai,hj,eq.trans_lt xj⟩,by rw [eq]; exact p⟩
  · obtain ⟨i,_,u⟩ := D.highRank j (decide_eq_true ⟨lo,hi⟩)
    exact ⟨i,D.shorten i j r _ b u⟩
  obtain ⟨i,_,u⟩ := D.specRank j (decide_eq_true sp)
  exact ⟨i,D.shorten i j r _ b u⟩

end Logic

end ES7.ContactG

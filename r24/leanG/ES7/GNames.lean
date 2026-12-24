import ES7.ContactG
import ES7.Segment

/- Adapted from Ali Uyar, ES7 at 446dcfe6 (MIT, see LICENSE-Uyar.txt). -/
noncomputable section
namespace ES7.ContactG
open Finset Frame

section Low
variable {z : ℕ} {n : ℕ} (D : ContactG z n)

def low := D.W \ D.F.high D.W
def core := D.W ∪ (Finset.range ((6+z)+6)).image D.q

theorem sub : D.W ⊆ D.R := D.first.sub
theorem no : ¬ D.F.Has true D.W 6 := D.first.no

theorem counts : 1 ≤ n ∧ n ≤ 11 ∧ D.low.card = (23-z) - n ∧ D.low.card ≤ 20 := by
  have hh : D.F.high D.W ⊆ D.W := fun _ h => (mem_high.mp h).1
  have span := D.highRange
  unfold AdmissibleG at span
  rw [low,card_sdiff_of_subset hh,D.size,D.highSize]
  omega

theorem lowW : D.low ⊆ D.W := sdiff_subset
theorem Wcore : D.W ⊆ D.core := subset_union_left
theorem WQ : D.W ⊆ D.F.Q := Subset.trans D.sub D.w.sub

theorem qMem {i : ℕ} (h : i ≤ (6+z)+5) : D.q i ∈ D.core :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega)))

theorem qQ {i : ℕ} (h : i ≤ (6+z)+5) : D.q i ∈ D.F.Q := by
  by_cases e : i = 0
  · subst i
    exact D.WQ D.last
  by_cases z : 6 ≤ i ∧ i ≤ (6+z)
  · exact D.w.sub (D.rejected i z.1 z.2)
  exact D.w.bal.1 (D.kept i (by omega))

theorem coreQ : D.core ⊆ D.F.Q := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact D.WQ h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact D.qQ (Nat.le_of_lt_succ (mem_range.mp hj))

theorem early {x : ℝ} (hx : x ∈ D.core) (le : x ≤ D.q 0) : x ∈ D.W := by
  rcases mem_union.mp hx with h | h
  · exact h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  by_cases j0 : j = 0
  · exact j0.symm ▸ D.last
  exact (le.not_gt (D.mono 0 j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj)))).elim

theorem coreBefore {x y : ℝ} (hx : x ∈ D.core) (hy : y ∈ D.W) (xy : x < y) : x ∈ D.W :=
  D.early hx (xy.le.trans (D.mx _ hy))

theorem incW {x y : ℝ} {c : Bool} {r : ℕ} (hx : x ∈ D.W) (h : D.F.inc D.core c r x y) :
    D.F.inc D.W c r x y := h.restrict (fun _ hi ix => D.coreBefore hi hx ix)

theorem no_three {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ¬ D.F.inc D.core false 3 x y := by
  intro h
  exact D.w.no_cap_end D.gp D.avoid y (D.sub hy) (((D.incW hx h).witness D.WQ hx hy xy).1.mono D.WQ)

theorem no_high {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.low) (xy : x < y) :
    ¬ D.F.inc D.core true 3 x y := by
  intro h
  have yw := D.lowW hy
  exact (mem_sdiff.mp hy).2 (mem_high.mpr ⟨yw,((D.incW hx h).witness D.WQ hx yw xy).1⟩)

theorem no_r4 {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ¬ D.F.inc D.core true 4 x y :=
  fun h => D.no ((D.incW hx h).witness D.WQ hx hy xy).1.has

def hit (y : ℝ) (r s : ℕ) : Prop :=
  ∃ x ∈ D.W, x < y ∧ D.F.inc D.core true r x y ∧ D.F.inc D.core false s x y

def col (y : ℝ) (r : ℕ) := Threshold.stop (D.hit y r)

theorem col_spec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) :
    D.col y r ≤ 3 ∧ ∀ s, D.hit y r s ↔ s < D.col y r := by
  apply Threshold.exact_stop
  · rintro ⟨x,hx,xy,_,c⟩
    exact D.no_three hx hy xy c
  rintro i ⟨x,hx,xy,h,k⟩
  exact ⟨x,hx,xy,h,k.shrink⟩

theorem col_dec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) : D.col y (r+1) ≤ D.col y r := by
  by_contra! h
  obtain ⟨x,hx,xy,hi,hj⟩ := (D.col_spec hy (r+1)).2 _ |>.mpr h
  exact (lt_irrefl _) (((D.col_spec hy r).2 _).mp ⟨x,hx,xy,hi.shrink,hj⟩)

theorem cell_bounds {y : ℝ} (hy : y ∈ D.low) {r s : ℕ} (h : D.hit y r s) : r < 3 ∧ s < 3 := by
  refine ⟨?_,lt_of_lt_of_le (((D.col_spec (D.lowW hy) r).2 _).mp h) (D.col_spec (D.lowW hy) r).1⟩
  obtain ⟨x,hx,xy,u,_⟩ := h
  obtain ⟨le,hiff⟩ := Threshold.exact_stop (p := fun n => D.F.inc D.core true n x y)
    (D.no_high hx hy xy) (fun _ => inc.shrink)
  exact ((hiff _).mp u).trans_le le

theorem different_label {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ∃ r s, D.hit y r s ∧ ¬ D.hit x r s := by
  obtain ⟨r,_,r1,r2⟩ := Threshold.last (p := fun n => D.F.inc D.core true n x y)
    (D.no_r4 hx hy xy) inc.zero (fun _ => inc.shrink)
  obtain ⟨s,_,s1,s2⟩ := Threshold.last (p := fun n => D.F.inc D.core false n x y)
    (D.no_three hx hy xy) inc.zero (fun _ => inc.shrink)
  refine ⟨r,s,⟨x,hx,xy,r1,s1⟩,?_⟩
  rintro ⟨z,hz,zx,u,v⟩
  rcases turn_cases D.gp true (D.WQ hz) (D.WQ hx) (D.WQ hy) zx xy with t | t
  · exact r2 (u.next (D.Wcore hz) zx t)
  exact s2 (v.next (D.Wcore hz) zx t)

end Low

section Catalogue
variable {z : ℕ} {n : ℕ} (D : ContactG z n)

def Fits (y : ℝ) (i : ℕ) : Prop :=
  i < 20 ∧ ∀ r, r < 3 → D.col y r = lowColumn i r

theorem naming {y : ℝ} (hy : y ∈ D.low) : ∃ i, D.Fits y i := by
  let f (r : ℕ) : Fin 4 := ⟨D.col y r, Nat.lt_succ_of_le (D.col_spec (D.lowW hy) r).1⟩
  obtain ⟨i,h0,h1,h2⟩ := lowCatalogue_complete (f 0) (f 1) (f 2)
    (D.col_dec (D.lowW hy) 1) (D.col_dec (D.lowW hy) 0)
  refine ⟨i,i.isLt,?_⟩
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  exact h2.symm

def index (y : ℝ) : ℕ := if h : y ∈ D.low then (D.naming h).choose else 0

theorem fits {y : ℝ} (hy : y ∈ D.low) : D.Fits y (D.index y) := by
  rw [index,dite_eq_left hy]
  exact (D.naming hy).choose_spec

theorem index_eq {y : ℝ} {i : ℕ} (hy : y ∈ D.low) (hi : D.Fits y i) : D.index y = i := by
  have hf := D.fits hy
  have eq : ∀ r, r < 3 → lowColumn (D.index y) r = lowColumn i r :=
    fun r hr => (hf.2 r hr).symm.trans (hi.2 r hr)
  exact congrArg Fin.val (lowCatalogue_unique ⟨_,hf.1⟩ ⟨_,hi.1⟩
    (eq 0 (by decide)) (eq 1 (by decide)) (eq 2 (by decide)))

theorem index_ne {x y : ℝ} (hx : x ∈ D.low) (hy : y ∈ D.low) (xy : x < y) :
    D.index x ≠ D.index y := by
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.lowW hx) (D.lowW hy) xy
  have hr := (D.cell_bounds hy h).1
  intro e
  apply hn
  rw [(D.col_spec (D.lowW hx) r).2,(D.fits hx).2 r hr,e,← (D.fits hy).2 r hr,← (D.col_spec (D.lowW hy) r).2]
  exact h

theorem index_inj : Set.InjOn D.index (↑D.low : Set ℝ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (D.index_ne hx hy h he).elim
  · exact h
  exact (D.index_ne hy hx h he.symm).elim

def names : Finset ℕ := D.low.image D.index

theorem names_card : D.names.card = (23-z) - n :=
  (card_image_of_injOn D.index_inj).trans D.counts.2.2.1

theorem below {i : ℕ} (hi : i ∈ D.names) : i < 20 := by
  obtain ⟨_,hx,rfl⟩ := mem_image.mp hi
  exact (D.fits hx).1

def owner (i : ℕ) : ℝ := if h : i ∈ D.names then (mem_image.mp h).choose else D.q 0

theorem owns {i : ℕ} (hi : i ∈ D.names) : D.owner i ∈ D.low ∧ D.index (D.owner i) = i := by
  rw [owner,dite_eq_left hi]
  exact (mem_image.mp hi).choose_spec

theorem identify {x : ℝ} (hx : x ∈ D.low) : D.owner (D.index x) = x := by
  have h := D.owns (show D.index x ∈ D.names from mem_image_of_mem _ hx)
  exact D.index_inj h.1 hx h.2

theorem matchesCell {i : ℕ} (hi : i ∈ D.names) {r : ℕ} (hr : r < 3) (s : ℕ) :
    D.hit (D.owner i) r s ↔ s < lowColumn i r := by
  have h := D.owns hi
  rw [(D.col_spec (D.lowW h.1) r).2,(D.fits h.1).2 r hr,h.2]

theorem inclusion {i j : ℕ} (hi : i ∈ D.names) (hj : j ∈ D.names) (ne : i ≠ j)
    (sub : ∀ r, r < 3 → lowColumn i r ≤ lowColumn j r) : D.owner i < D.owner j := by
  rcases lt_trichotomy (D.owner i) (D.owner j) with lt | eq | gt
  · exact lt
  · exact (ne ((D.owns hi).2.symm.trans ((congrArg D.index eq).trans (D.owns hj).2))).elim
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.lowW (D.owns hj).1) (D.lowW (D.owns hi).1) gt
  have hr := (D.cell_bounds (D.owns hi).1 h).1
  exact (hn ((D.matchesCell hj hr s).mpr (((D.matchesCell hi hr s).mp h).trans_le (sub r hr)))).elim

end Catalogue

section Activation
variable {z : ℕ} {n : ℕ} (D : ContactG z n) {a b d : ℝ}

theorem triple_min :
    ∃ a ∈ D.W, ∃ b ∈ D.W, ∃ d ∈ D.W, a < b ∧ b < d ∧
      (∀ i ∈ D.W, a ≤ i) ∧ (∀ i ∈ D.W, i < b → i = a) ∧
      ∀ i ∈ D.W, i < d → i = a ∨ i = b := by
  obtain ⟨a,ha,ma⟩ := exists_min_image D.W id ⟨(D.q 0),D.last⟩
  have sz : 5 ≤ D.W.card := by rw [D.size]; have := D.highRange.1; omega
  obtain ⟨b,hb,ab,mb⟩ := second ha (by omega) ma
  have sz' : ((D.W.erase a).erase b).card ≥ 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.ne',hb⟩),card_erase_of_mem ha]; omega
  obtain ⟨d,hd,md⟩ := exists_min_image ((D.W.erase a).erase b) id (card_pos.mp (by omega))
  obtain ⟨db,hd'⟩ := mem_erase.mp hd
  obtain ⟨da,hw⟩ := mem_erase.mp hd'
  refine ⟨a,ha,b,hb,d,hw,ab,(mb d hw da).lt_of_ne db.symm,ma,?_,?_⟩
  · intro i hi ib
    exact Classical.byContradiction fun ne => ib.not_ge (mb i hi ne)
  intro i hi lt
  by_contra! h
  exact lt.not_ge (md i (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hi⟩⟩))

private theorem first_name (ha : a ∈ D.low) (ma : ∀ i ∈ D.W, a ≤ i) :
    D.index a = 0 := by
  refine D.index_eq ha ⟨by decide,?_⟩
  intro r hr
  have hz : D.col a r = 0 := by
    by_contra! h
    obtain ⟨i,hi,lt,_⟩ := ((D.col_spec (D.lowW ha) r).2 0).mpr (Nat.pos_of_ne_zero h)
    exact lt.not_ge (ma i hi)
  rw [hz]
  exact (show ∀ j : Fin 3, 0 = lowColumn 0 j by decide +kernel) ⟨r,hr⟩

private theorem second_name (ha : a ∈ D.W) (hb : b ∈ D.low) (ab : a < b)
    (ma : ∀ i ∈ D.W, a ≤ i) (mb : ∀ i ∈ D.W, i < b → i = a) :
    D.index b = 1 := by
  have none : ∀ c n, D.F.inc D.core c n a b → n = 0 := by
    intro c n h
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨i,hi,ia,_⟩ := h
      exact (ia.not_ge (ma i (D.early hi (ia.le.trans (D.mx _ ha))))).elim
  have cell : D.hit b 0 0 := ⟨a,ha,ab,inc.zero,inc.zero⟩
  have one := ((D.col_spec (D.lowW hb) 0).2 0).mp cell
  refine D.index_eq hb ⟨by decide,?_⟩
  intro r hr
  have bound : ∀ s, s < D.col b r → r = 0 ∧ s = 0 := by
    intro s h
    obtain ⟨i,hi,ib,u,v⟩ := ((D.col_spec (D.lowW hb) r).2 s).mpr h
    rw [mb i hi ib] at u v
    exact ⟨none _ _ u,none _ _ v⟩
  have eq : lowColumn 1 r = if r = 0 then 1 else 0 :=
    (show ∀ j : Fin 3, lowColumn 1 j = if j.val = 0 then 1 else 0 by decide +kernel) ⟨r,hr⟩
  rw [eq]
  specialize bound (D.col b r - 1)
  split <;> subst_vars <;> omega

private theorem third_cells (ha : a ∈ D.W) (_hb : b ∈ D.W) (hd : d ∈ D.W)
    (_ab : a < b) (bd : b < d) (ma : ∀ i ∈ D.W, a ≤ i)
    (md : ∀ i ∈ D.W, i < d → i = a ∨ i = b) (c : Bool) (t : D.F.turn c a b d)
    (i : ℝ) (hi : i ∈ D.W) (id : i < d) (e : Bool) (r : ℕ)
    (u : D.F.inc D.core e r i d) : r = 0 ∨ (r = 1 ∧ e = c) := by
  cases r with
  | zero => exact .inl rfl
  | succ r =>
    obtain ⟨j,hj,ji,ti,v⟩ := u
    have jw := D.early hj ((ji.trans id).le.trans (D.mx _ hd))
    have ia : i ≠ a := (lt_of_le_of_lt (ma j jw) ji).ne'
    have ib := (md i hi id).resolve_left ia
    subst i
    have ja := (md j jw (ji.trans bd)).resolve_right ji.ne
    subst j
    have ec : e = c := by
      by_contra h
      have eq : e = !c := by cases e <;> cases c <;> simp_all
      exact t.flip (eq ▸ ti)
    cases r with
    | zero => exact .inr ⟨rfl,ec⟩
    | succ r =>
      obtain ⟨k,hk,ka,_⟩ := v
      exact (ka.not_ge (ma k (D.early hk (ka.le.trans (D.mx _ ha))))).elim

theorem initial : 0 ∈ D.names ∧ 1 ∈ D.names ∧ (2 ∈ D.names ∨ 3 ∈ D.names) := by
  obtain ⟨a,ha,b,hb,d,hd,ab,bd,ma,mb,md⟩ := D.triple_min
  have small : ∀ i ∈ D.W, i ≤ d → i ∈ D.low := by
    intro i hi le
    refine mem_sdiff.mpr ⟨hi,?_⟩
    intro h
    obtain ⟨U,hu,sz,_,_,mx⟩ := (mem_high.mp h).2
    have sub : U ⊆ ({a,b,d} : Finset ℝ) := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      rcases ((mx y hy).trans le).eq_or_lt with rfl | lt
      · exact .inr (.inr rfl)
      exact (md y (hu hy) lt).elim Or.inl (fun eq => .inr (.inl eq))
    have bound := card_le_card sub
    rw [card_insert_of_notMem (by simp [ab.ne,(ab.trans bd).ne]),card_pair bd.ne,sz] at bound
    omega
  have al := small a ha (ab.trans bd).le
  have bl := small b hb bd.le
  have dl := small d hd le_rfl
  refine ⟨mem_image.mpr ⟨a,al,D.first_name al ma⟩,mem_image.mpr ⟨b,bl,D.second_name ha bl ab ma mb⟩,?_⟩
  have d0 := D.index_ne al dl (ab.trans bd)
  have d1 := D.index_ne bl dl bd
  rw [D.first_name al ma] at d0
  rw [D.second_name ha bl ab ma mb] at d1
  have calcIdx := D.fits dl
  have htable : ∀ i : Fin 20, i.val ≠ 0 → i.val ≠ 1 → lowColumn i 0 ≤ 2 →
      lowColumn i 1 ≤ 1 → lowColumn i 2 = 0 →
      (lowColumn i 0 ≤ 1 ∨ lowColumn i 1 = 0) → i.val = 2 ∨ i.val = 3 := by decide +kernel
  have choice : ∃ c, D.F.turn c a b d :=
    (turn_cases D.gp true (D.w.sub (D.sub ha)) (D.w.sub (D.sub hb)) (D.w.sub (D.sub hd))
      ab bd).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨c,t⟩ := choice
  have bounds : ∀ r s, s < D.col d r →
      (r = 0 ∨ (r = 1 ∧ true = c)) ∧ (s = 0 ∨ (s = 1 ∧ (!true) = c)) := by
    intro r s hs
    obtain ⟨i,hi,id,u,v⟩ := ((D.col_spec hd r).2 s).mpr hs
    exact ⟨D.third_cells ha hb hd ab bd ma md c t i hi id _ _ u,
      D.third_cells ha hb hd ab bd ma md c t i hi id _ _ v⟩
  have h2 := bounds 2 0
  have h0 := bounds 0 2
  have h1 := bounds 1 1
  have h01 := bounds 0 1
  have h10 := bounds 1 0
  have ne : (!true) ≠ true := by decide
  have idx : D.index d = 2 ∨ D.index d = 3 := by
    apply htable ⟨_,calcIdx.1⟩ d0.symm d1.symm
    · change lowColumn (D.index d) 0 ≤ 2
      rw [← calcIdx.2 0 (by decide)]
      omega
    · change lowColumn (D.index d) 1 ≤ 1
      rw [← calcIdx.2 1 (by decide)]
      by_contra! h
      exact ne (((h1 h).2.resolve_left (by decide)).2.trans ((h1 h).1.resolve_left (by decide)).2.symm)
    · change lowColumn (D.index d) 2 = 0
      rw [← calcIdx.2 2 (by decide)]
      omega
    change lowColumn (D.index d) 0 ≤ 1 ∨ lowColumn (D.index d) 1 = 0
    rw [← calcIdx.2 0 (by decide),← calcIdx.2 1 (by decide)]
    by_contra! h
    exact ne (((h01 h.1).2.resolve_left (by decide)).2.trans
      ((h10 (by omega)).1.resolve_left (by decide)).2.symm)
  exact idx.imp (fun e => mem_image.mpr ⟨d,dl,e⟩) (fun e => mem_image.mpr ⟨d,dl,e⟩)

end Activation

section Names
variable {z : ℕ} {n : ℕ} (D : ContactG z n) {i j k : ℕ}

/-- The final rejected point has index n+19+lastIdx. -/
def active (i : ℕ) := i ∈ D.names ∨ 20 ≤ i ∧ i ≤ n+24+(6+z)
def highPoint (i : ℕ) : ℝ :=
  if h : i-20 < n then (D.F.high D.W).orderEmbOfFin D.highSize ⟨i-20,h⟩ else D.q 0
def p (i : ℕ) := if i < 20 then D.owner i else
  if i < n+20 then D.highPoint i else D.q (i-(n+19))
def earlier (i j : ℕ) := D.p i < D.p j
def live (i j : ℕ) := D.active i ∧ D.active j ∧ D.earlier i j
def lastAt (i : ℕ) := D.active i ∧ i < n+20 ∧ D.p i = D.q 0

theorem lowActive (hi : D.active i) (li : i < 20) : i ∈ D.names :=
  hi.resolve_right (fun h => li.not_ge h.1)
theorem low_mem (hi : D.active i) (li : i < 20) : D.p i ∈ D.low := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.lowActive hi li)).1
theorem low_idx (hi : D.active i) (li : i < 20) : D.index (D.p i) = i := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.lowActive hi li)).2
theorem high_mem (lo : 20 ≤ i) (hi : i < n+20) : D.p i ∈ D.F.high D.W := by
  rw [p,ite_eq_right lo.not_gt,ite_eq_left hi,highPoint,dite_eq_left (by omega)]
  exact orderEmbOfFin_mem _ _ _
theorem high_lt (lo : 20 ≤ i) (ij : i < j) (hj : j < n+20) : D.p i < D.p j := by
  rw [p,ite_eq_right lo.not_gt,ite_eq_left (ij.trans hj),p,ite_eq_right (by omega),ite_eq_left hj,
    highPoint,highPoint,dite_eq_left (by omega),dite_eq_left (by omega)]
  apply ((D.F.high D.W).orderEmbOfFin D.highSize).strictMono
  show i - 20 < j - 20
  omega

theorem W_mem (hi : D.active i) (li : i < n+20) : D.p i ∈ D.W := by
  rcases lt_or_ge i 20 with l | l
  · exact D.lowW (D.low_mem hi l)
  exact (mem_high.mp (D.high_mem l li)).1

theorem W_onto {x : ℝ} (hx : x ∈ D.W) : ∃ i < n+20, D.active i ∧ D.p i = x := by
  by_cases hh : x ∈ D.F.high D.W
  · let f := (D.F.high D.W).orderEmbOfFin D.highSize
    have re : Set.range f = ↑(D.F.high D.W) := range_orderEmbOfFin _ _
    obtain ⟨j,hj⟩ := (show x ∈ Set.range f from re.symm ▸ (show x ∈ (↑(D.F.high D.W) : Set ℝ) from hh))
    refine ⟨j.val+20,by omega,.inr ⟨by omega,by omega⟩,?_⟩
    rw [p,ite_eq_right (by omega),ite_eq_left (by omega),highPoint,dite_eq_left (by omega),← hj]
    exact congrArg f (Fin.ext (by simp))
  have hl : x ∈ D.low := mem_sdiff.mpr ⟨hx,hh⟩
  have bi := (D.fits hl).1
  refine ⟨D.index x,by omega,.inl (mem_image_of_mem _ hl),?_⟩
  rw [p,ite_eq_left bi,D.identify hl]

theorem tailEq (lo : n+20 ≤ i) : D.p i = D.q (i-(n+19)) := by
  rw [p,ite_eq_right (by omega),ite_eq_right lo.not_gt]

theorem qEq (lo : 1 ≤ i) : D.p (n+19+i) = D.q i := by
  rw [D.tailEq (by omega),Nat.add_sub_cancel_left]

theorem range (hi : D.active i) : i ≤ n+24+(6+z) :=
  hi.elim (fun h => by have := D.below h; omega) (·.2)

theorem later (hi : D.active i) (lo : n+20 ≤ i) : D.q 0 < D.p i := by
  have b := D.range hi
  rw [D.tailEq lo]
  exact D.mono _ _ (by omega) (by omega)

theorem mem (hi : D.active i) : D.p i ∈ D.core := by
  rcases lt_or_ge i (n+20) with lt | ge
  · exact D.Wcore (D.W_mem hi lt)
  have h := D.range hi
  rw [D.tailEq ge]
  exact D.qMem (by omega)

theorem inQ (hi : D.active i) : D.p i ∈ D.F.Q := D.coreQ (D.mem hi)

theorem onto {x : ℝ} (hx : x ∈ D.core) :
    ∃ i < n+25+(6+z), D.active i ∧ D.p i = x := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,hi,ha,hp⟩ := D.W_onto h
    exact ⟨i,by omega,ha,hp⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have jb := mem_range.mp hj
  by_cases j0 : j = 0
  · subst j
    obtain ⟨i,hi,ha,hp⟩ := D.W_onto D.last
    exact ⟨i,by omega,ha,hp⟩
  exact ⟨n+19+j,by omega,.inr ⟨by omega,by omega⟩,D.qEq (by omega)⟩

theorem tail_lt (lo : n+20 ≤ i) (ij : i < j) (hj : D.active j) : D.p i < D.p j := by
  have h := D.range hj
  rw [D.tailEq lo,D.tailEq (by omega)]
  exact D.mono _ _ (by omega) (by omega)

theorem early_late (hi : D.active i) (hj : D.active j) (ij : i < j) (lj : n+20 ≤ j) :
    D.p i < D.p j := by
  rcases lt_or_ge i (n+20) with h | h
  · exact (D.mx _ (D.W_mem hi h)).trans_lt (D.later hj lj)
  exact D.tail_lt h ij hj

theorem inj (hi : D.active i) (hj : D.active j) (eq : D.p i = D.p j) : i = j := by
  have one : ∀ i j, D.active i → D.active j → i < j → D.p i ≠ D.p j := by
    intro i j ai aj ij h
    by_cases lj : n+20 ≤ j
    · exact (D.early_late ai aj ij lj).ne h
    by_cases li : 20 ≤ i
    · exact (D.high_lt li ij (by omega)).ne h
    have lowI := D.low_mem ai (by omega)
    by_cases jm : 20 ≤ j
    · exact (mem_sdiff.mp lowI).2 (h.symm ▸ D.high_mem jm (by omega))
    exact ij.ne ((D.low_idx ai (by omega)).symm.trans ((congrArg D.index h).trans (D.low_idx aj (by omega))))
  exact le_antisymm (le_of_not_gt fun h => one _ _ hj hi h eq.symm)
    (le_of_not_gt fun h => one _ _ hi hj h eq)

theorem prev (g : D.live i j) (lj : j < n+20) : i < n+20 := by
  by_contra! h
  exact (D.early_late g.2.1 g.1 (by omega) h).not_ge (le_of_lt g.2.2)

theorem succ (g : D.live i j) (li : n+20 ≤ i) : i < j := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact lt
  · exact (lt_irrefl _ g.2.2).elim
  exact (D.early_late g.2.1 g.1 gt li).not_ge (le_of_lt g.2.2) |>.elim

theorem suffix (_h : D.active i) (l : n+20 ≤ i) (u : i ≤ n+19+(6+z))
    (li : n+25 ≤ i) : D.p i ∈ D.R := by
  rw [D.tailEq l]
  exact D.rejected _ (by omega) (by omega)

theorem inR (hi : D.active i) (r : i < n+20 ∨ n+25 ≤ i ∧ i ≤ n+19+(6+z)) :
    D.p i ∈ D.R := by
  rcases r with r | ⟨a,b⟩
  · exact D.sub (D.W_mem hi r)
  exact D.suffix hi (by omega) b a

theorem inK (hi : D.active i) (r : (n+20 ≤ i ∧ i < n+25) ∨ n+19+(6+z) < i) :
    D.p i ∈ D.K := by
  have le := D.range hi
  rw [D.tailEq (by omega)]
  exact D.kept _ (by omega)

theorem high_edge (li : 20 ≤ i) (g : D.live i j) (lj : j < n+20) :
    D.F.inc D.core false 1 (D.p i) (D.p j) :=
  (high_cap D.gp D.WQ D.no (D.high_mem li (D.prev g lj)) (D.W_mem g.2.1 lj) g.2.2).widen D.Wcore

theorem forced (i j : ℕ) (g : decide (i < j ∧ (n+20 ≤ j ∨
    (j < 20 ∧ lowColumn i 0 ≤ lowColumn j 0 ∧ lowColumn i 1 ≤ lowColumn j 1 ∧ lowColumn i 2 ≤ lowColumn j 2) ∨
    (20 ≤ j ∧ (20 ≤ i ∨ lowColumn i 0 ≤ 1)))) = true)
    (hi : D.active i) (hj : D.active j) : D.earlier i j := by
  obtain ⟨ij,h⟩ := of_decide_eq_true g
  rcases lt_or_ge j (n+20) with lj | lj
  · rcases h.resolve_left lj.not_ge with ⟨l,a,b,c⟩ | ⟨h',e⟩
    · have li := ij.trans l
      rw [earlier,p,ite_eq_left li,p,ite_eq_left l]
      refine D.inclusion (D.lowActive hi li) (D.lowActive hj l) ij.ne ?_
      intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl <;> assumption
    rcases lt_or_ge i 20 with li | li
    · by_contra hn
      have ji : D.live j i := ⟨hj,hi,(le_of_not_gt hn).lt_of_ne (fun h => ij.ne (D.inj hi hj h.symm))⟩
      have rank := D.high_edge h' ji (by omega)
      have iw := D.W_mem hi (by omega)
      have hit : D.hit (D.p i) 0 1 := ⟨D.p j,D.W_mem hj lj,ji.2.2,inc.zero,rank⟩
      have lt := ((D.col_spec iw 0).2 1).mp hit
      rw [(D.fits (D.low_mem hi li)).2 _ (by decide),D.low_idx hi li] at lt
      exact lt.not_ge (e.resolve_left li.not_ge)
    exact D.high_lt li ij lj
  exact D.early_late hi hj ij lj

end Names

section ContactRules
variable {z : ℕ} {n : ℕ} (D : ContactG z n) {i j k l : ℕ}

theorem trans (i j k : ℕ) (a : D.live i j) (b : D.live j k) : D.live i k :=
  ⟨a.1,b.2.1,lt_trans a.2.2 b.2.2⟩

theorem reverse_lt (hi : D.active i) (hj : D.active j) (ne : i ≠ j) (h : ¬ D.earlier i j) :
    D.earlier j i := (le_of_not_gt h).lt_of_ne (fun eq => ne (D.inj hi hj eq.symm))

def raw (i j k : ℕ) : Prop :=
  let a := D.p i
  let b := D.p j
  let d := D.p k
  let lo := min a (min b d)
  let hi := max a (max b d)
  D.F.turn true lo (a+b+d-lo-hi) hi

def T (i j k : ℕ) : Prop :=
  if i ≤ j then
    if j ≤ k then D.raw i j k else if i ≤ k then D.raw i k j else D.raw k i j
  else
    if i ≤ k then D.raw j i k else if j ≤ k then D.raw j k i else D.raw k j i

theorem raw12 (i j k : ℕ) : D.raw i j k = D.raw j i k := by
  unfold raw
  simp only [min_left_comm (D.p i) (D.p j),max_left_comm (D.p i) (D.p j),add_comm (D.p i) (D.p j)]

theorem raw23 (i j k : ℕ) : D.raw i j k = D.raw i k j := by
  unfold raw
  simp only [min_comm (D.p j) (D.p k),max_comm (D.p j) (D.p k),add_right_comm (D.p i) (D.p j)]

theorem raw_eq (i j k : ℕ) : D.T i j k = D.raw i j k := by
  unfold T
  split
  · split
    · rfl
    split
    · exact D.raw23 _ _ _
    exact (D.raw12 _ _ _).trans (D.raw23 _ _ _)
  split
  · exact D.raw12 _ _ _
  split
  · exact (D.raw23 _ _ _).trans (D.raw12 _ _ _)
  exact (D.raw12 _ _ _).trans ((D.raw23 _ _ _).trans (D.raw12 _ _ _))

theorem orient (ij : D.earlier i j) (jk : D.earlier j k) :
    D.T i j k = D.F.turn true (D.p i) (D.p j) (D.p k) := by
  rw [raw_eq]
  unfold earlier at *
  simp only [raw,min_eq_left ij.le,min_eq_left jk.le,max_eq_right jk.le,max_eq_right (ij.trans jk).le]
  ring_nf

def sign (c : Bool) (i j k : ℕ) := if c then D.T i j k else ¬ D.T i j k

theorem read (c : Bool) (h : D.live i j) (g : D.live j k) (t : D.sign c i j k) :
    D.F.turn c (D.p i) (D.p j) (D.p k) := by
  unfold sign at t
  rw [D.orient h.2.2 g.2.2] at t
  cases c
  · exact (turn_cases D.gp true (D.inQ h.1) (D.inQ g.1) (D.inQ g.2.1) h.2.2 g.2.2).resolve_left t
  exact t

theorem write (c : Bool) (h : D.live i j) (g : D.live j k)
    (t : D.F.turn c (D.p i) (D.p j) (D.p k)) : D.sign c i j k := by
  unfold sign
  rw [D.orient h.2.2 g.2.2]
  cases c
  · exact fun u => Frame.turn.flip u t
  exact t

def I (c : Bool) (i j r : ℕ) := D.live i j ∧ D.F.inc D.core c r (D.p i) (D.p j)
def A (c : Bool) (i j k : ℕ) := D.live i j ∧ D.live j k ∧
  ∃ x ∈ D.core, D.F.Path4 c (D.p i) x (D.p j) (D.p k)
def E (c : Bool) (i k : ℕ) := ∃ x y, D.F.Path4 c (D.p i) x y (D.p k)

theorem baseI (c : Bool) (i j : ℕ) (h : D.live i j) : D.I c i j 0 := ⟨h,inc.zero⟩
theorem liveI (c : Bool) (i j r : ℕ) (h : D.I c i j r) : D.live i j := h.1
theorem downI (c : Bool) (i j r : ℕ) (h : D.I c i j (r+1)) : D.I c i j r := ⟨h.1,h.2.shrink⟩
theorem growI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c j k (r+1) :=
  ⟨g,h.2.next (D.mem h.1.1) h.1.2.2 (D.read c h.1 g t)⟩

theorem raiseI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c i k r :=
  ⟨D.trans _ _ _ h.1 g,h.2.raise D.coreQ (D.inQ h.1.1)
    (D.inQ g.1) (D.inQ g.2.1) h.1.2.2 g.2.2 (D.read c h.1 g t)⟩

theorem lowerI (c : Bool) (i j k r : ℕ) (h : D.I c i k r) (l : D.live i j)
    (g : D.live j k) (t : D.sign (!c) i j k) : D.I c i j r := by
  have v := D.read (!c) l g t
  exact ⟨l,h.2.lower D.gp D.coreQ
    (D.inQ l.1) (D.inQ g.1) (D.inQ g.2.1) l.2.2 g.2.2 v⟩

theorem four (c : Bool) (i j k l : ℕ)
    (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.A c i k l :=
  ⟨D.trans _ _ _ a b,d,D.p j,D.mem b.1,D.inQ a.1,D.inQ b.1,D.inQ d.1,D.inQ d.2.1,
    a.2.2,b.2.2,d.2.2,D.read c a b u,D.read c b d v⟩

theorem fourLive (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.live i j := a.1

theorem fourI (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.I c j k 2 := by
  obtain ⟨l,g,x,hx,p⟩ := a
  exact ⟨g,(inc.zero.next (D.mem l.1) p.lab p.tabd).next hx p.lbd p.tbde⟩

theorem fourT (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.sign c i j k := by
  obtain ⟨l,g,x,_,p⟩ := a
  exact D.write c l g (join p.ma p.mb p.md p.me p.lab p.lbd p.lde p.tabd p.tbde).2

theorem fourE (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.E c i k := by
  obtain ⟨_,_,x,_,p⟩ := a
  exact ⟨x,_,p⟩

theorem polygon (c : Bool) (i j k l : ℕ)
    (u : D.A c i j k) (d : D.live k l) (v : D.sign c j k l) (w : D.E (!c) i l) : False := by
  obtain ⟨_,b,x,_,p⟩ := u
  obtain ⟨y,z,q⟩ := w
  exact clash54 D.avoid (show D.F.Path5 c (D.p i) x (D.p j) (D.p k) (D.p l) from
    ⟨p.ma,p.mb,p.md,p.me,D.inQ d.2.1,p.lab,p.lbd,p.lde,d.2.2,p.tabd,p.tbde,D.read c b d v⟩) q

theorem packet0 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c i k l) : D.sign c i j l := by
  have t := skip_right (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c (D.trans i j k a b) d v)
  exact D.write c a (D.trans j k l b d) t

theorem packet1 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i j l := by
  have t := join (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c b d v)
  exact D.write c a (D.trans j k l b d) t.1

theorem packet2 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i k l := by
  have t := join (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c b d v)
  exact D.write c (D.trans i j k a b) d t.2

theorem packet3 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j l) (v : D.sign c j k l) : D.sign c i k l := by
  have t := skip_left (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a (D.trans j k l b d) u) (D.read c b d v)
  exact D.write c (D.trans i j k a b) d t


def B (i j k : ℕ) := D.live i j ∧ D.live j k ∧ ∃ x ∈ D.core, ∃ y ∈ D.core,
  D.F.Path5 true (D.p i) x y (D.p j) (D.p k)
def C (i k : ℕ) := D.live i k ∧ ∃ x y z u, D.F.Path6 true (D.p i) x y z u (D.p k)

theorem five (i j k l : ℕ) (u : D.A true i j k) (v : D.live k l)
    (t : D.T j k l) : D.B i k l := by
  obtain ⟨a,b,x,hx,p⟩ := u
  exact ⟨D.trans _ _ _ a b,v,x,hx,_,D.mem b.1,p.ma,p.mb,p.md,p.me,D.inQ v.2.1,
    p.lab,p.lbd,p.lde,v.2.2,p.tabd,p.tbde,D.read true b v t⟩

theorem fiveLive (i j k : ℕ) (u : D.B i j k) : D.live i j := u.1
theorem fiveI (i j k : ℕ) (u : D.B i j k) : D.I true j k 3 := by
  obtain ⟨a,b,x,hx,y,hy,p⟩ := u
  exact ⟨b,((inc.zero.next (D.mem a.1) p.lab p.tabd).next hx p.lbd p.tbde).next hy p.lde p.tdef⟩
theorem fiveT (i j k : ℕ) (u : D.B i j k) : D.T i j k := by
  obtain ⟨a,b,x,hx,y,hy,p⟩ := u
  exact D.write true a b (p.chain _ (by simp) _ (by simp) _ (by simp) a.2.2 b.2.2)

theorem six (i j k l : ℕ) (u : D.B i j k) (v : D.live k l)
    (t : D.T j k l) : D.C i l := by
  obtain ⟨a,b,x,_,y,_,p⟩ := u
  exact ⟨D.trans _ _ _ a (D.trans _ _ _ b v),x,y,_,_,p.ma,p.mb,p.md,p.me,p.mf,D.inQ v.2.1,
    p.lab,p.lbd,p.lde,p.lef,v.2.2,p.tabd,p.tbde,p.tdef,D.read true b v t⟩
theorem sixLive (i k : ℕ) (u : D.C i k) : D.live i k := u.1
theorem sixT (i j k : ℕ) (u : D.C i k) (a : D.live i j) (b : D.live j k) : D.T i j k := by
  obtain ⟨_,_,_,_,_,p⟩ := u
  exact D.write true a b (p.inside D.gp D.avoid (D.inQ b.1) a.2.2 b.2.2)

end ContactRules

section Counting
variable {z : ℕ} {n : ℕ} (D : ContactG z n)

def used (i : ℕ) := i ∈ D.names
instance (i : ℕ) : Decidable (D.used i) := inferInstanceAs (Decidable (i ∈ D.names))
def prefixSize (i : ℕ) := (D.names.filter (· < i)).card
def count (i k : ℕ) := k ≤ D.prefixSize i

theorem init0 : D.used 0 := D.initial.1
theorem init1 : D.used 1 := D.initial.2.1
theorem init2 (h : ¬ D.used 2) (g : ¬ D.used 3) : False := D.initial.2.2.elim h g

theorem addRow (i : ℕ) : D.prefixSize (i+1) = D.prefixSize i + if D.used i then 1 else 0 := by
  classical
  by_cases h : D.used i
  · have eq : D.names.filter (· < i+1) = insert i (D.names.filter (· < i)) := by
      ext j
      simp only [mem_insert,mem_filter]
      have h' : i ∈ D.names := h
      constructor
      · rintro ⟨hj,lt⟩
        exact (Nat.lt_succ_iff.mp lt).eq_or_lt.imp id (fun e => ⟨hj,e⟩)
      rintro (rfl | ⟨hj,lt⟩)
      · exact ⟨h',by omega⟩
      exact ⟨hj,by omega⟩
    rw [ite_eq_left h,prefixSize,eq,card_insert_of_notMem (by simp)]
    rfl
  have eq : D.names.filter (· < i+1) = D.names.filter (· < i) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj,lt⟩
      exact ⟨hj,(Nat.lt_succ_iff.mp lt).lt_of_ne (fun he => h (he ▸ hj))⟩
    exact fun hh => ⟨hh.1,hh.2.trans (Nat.lt_succ_self _)⟩
  rw [ite_eq_right h,add_zero,prefixSize,eq]
  rfl

theorem count0 (i : ℕ) : D.count i 0 := Nat.zero_le _

theorem countHigh (i k : ℕ) (g : decide (i < k) = true) (h : D.count i k) : False := by
  have sub : D.names.filter (· < i) ⊆ Finset.range i := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  have le := card_le_card sub
  rw [card_range] at le
  exact (of_decide_eq_true g).not_ge (le_trans h le)

theorem growCount (i k : ℕ) (h : D.count i k) : D.count (i+1) k := by
  classical
  unfold count at *
  rw [addRow]
  exact h.trans (Nat.le_add_right _ _)

theorem incCount (i k : ℕ) (h : D.count i k) (p : D.used i) : D.count (i+1) (k+1) := by
  classical
  unfold count at *
  rw [addRow,ite_eq_left p]
  omega

theorem prevCount (i k : ℕ) (h : D.count (i+1) (k+1)) : D.count i k := by
  classical
  unfold count at *
  rw [addRow] at h
  split at h <;> omega

theorem sameCount (i k : ℕ) (h : D.count (i+1) k) (n : ¬ D.used i) : D.count i k := by
  classical
  unfold count at *
  rwa [addRow,ite_eq_right n,add_zero] at h

theorem finalCount : D.prefixSize 20 = (23-z) - n := by
  unfold prefixSize
  rw [filter_true_of_mem (fun _ hi => D.below hi),D.names_card]

theorem totalUsed : D.count 20 ((23-z) - n) := D.finalCount.ge
theorem excess (h : D.count 20 ((23-z) - n + 1)) : False := by
  rw [count,finalCount] at h
  omega

theorem fullUsed (i : ℕ) (g : decide ((23-z) - n = 20 ∧ i < 20) = true) : D.used i := by
  obtain ⟨cnt,hi⟩ := of_decide_eq_true g
  have eq : D.names = Finset.range 20 := by
    apply eq_of_subset_of_card_le (fun _ h => mem_range.mpr (D.below h))
    rw [card_range,D.names_card,cnt]
  exact (show i ∈ D.names by rw [eq]; exact mem_range.mpr hi)



end Counting

end ES7.ContactG

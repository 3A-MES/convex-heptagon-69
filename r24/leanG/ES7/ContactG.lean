import ES7.FirstG

/-! A contact with k rejected points strictly after the first endpoint.
The last rejected point (index 6+k) starts the final retained cup. -/

noncomputable section
namespace ES7
open Finset Frame

/-- Zero is the original F case. -/
def AdmissibleG (k h : ℕ) : Prop :=
  k ≤ 18 ∧ max 1 (23 - k - 20) ≤ h ∧ h ≤ min 11 (23 - k - 4)

/-- Variable-length counterpart of ES7.Contact. Only the two retained
blocks are required to be cups. In particular no turn among the intermediate
rejections, and no second six-cup sharing the first five vertices, is assumed. -/
structure ContactG (k h : ℕ) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  K : Finset ℝ
  R : Finset ℝ
  W : Finset ℝ
  w : F.Witnesses K R
  total : R.card = 24
  size : W.card = 23 - k
  highSize : (F.high W).card = h
  highRange : AdmissibleG k h
  q : ℕ → ℝ
  first : F.FirstG R W (q 6)
  after : (R.filter (q 6 < ·)).card = k
  last : q 0 ∈ W
  mx : ∀ i ∈ W, i ≤ q 0
  mono : ∀ i j, i < j → j ≤ 6+k+5 → q i < q j
  kept : ∀ i, (1 ≤ i ∧ i ≤ 5) ∨ (6+k < i ∧ i ≤ 6+k+5) → q i ∈ K
  rejected : ∀ i, 6 ≤ i → i ≤ 6+k → q i ∈ R
  cover : ∀ t ∈ R, q 6 ≤ t → ∃ i, 6 ≤ i ∧ i ≤ 6+k ∧ q i = t
  cups : ∀ i j l, i < j → j < l → l ≤ 6+k+5 →
    (l ≤ 5 ∨ 6+k ≤ i) → F.turn true (q i) (q j) (q l)
  fall : F.Falls (q 0) (q 6)
  shared : ∃ x ∈ W, ∃ a ∈ W, ∃ b ∈ W, ∃ d ∈ W, ∃ p ∈ W,
    F.Path6 true x a b d p (q 6)

/-- At k = 0 the middle interval is a singleton. The extra disjunct
in Uyar's cups field is then vacuous. -/
def ContactG.toF {h : ℕ} (D : ContactG 0 h) : Contact false h := by
  have bounds := D.highRange
  unfold AdmissibleG at bounds
  refine ⟨D.S,D.gp,D.avoid,D.F,D.K,D.R,D.W,D.w,D.first.sub,D.size,D.first.no,
    D.highSize,?_,D.q,D.last,D.mx,D.mono,D.kept,D.rejected,?_,D.fall,?_⟩
  · change 23 - 20 ≤ h ∧ h ≤ 23 - 12
    omega
  · intro i j l ij jl hl cases
    apply D.cups i j l ij jl hl
    change l ≤ 5 ∨ 6 ≤ i ∨ (6 ≤ i ∧ l ≤ 6) at cases
    omega
  obtain ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩ := D.shared
  exact ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup,by simp⟩

namespace Frame
variable {S : Finset Point} {F : Frame S} {K R W M : Finset ℝ}
  {e z : ℝ} {k : ℕ}

/-- An increasing run of the right size enumerates the entire suffix. -/
private theorem coverG {q : ℕ → ℝ} (run : Run q M 6 (6+k)) (sz : M.card = k+1) :
    ∀ t ∈ M, ∃ i, 6 ≤ i ∧ i ≤ 6+k ∧ q i = t := by
  let f := fun i : ℕ => q (6+i)
  have sub : (range (k+1)).image f ⊆ M := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact run.mem _ (by omega) (by have := mem_range.mp hi; omega)
  have inj : Set.InjOn f (↑(range (k+1)) : Set ℕ) := by
    intro i hi j hj eq
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    change q (6+i) = q (6+j) at eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((run.lt (6+i) (6+j) (by omega) (by omega) (by omega)).ne eq).elim
    · rfl
    exact ((run.lt (6+j) (6+i) (by omega) (by omega) (by omega)).ne eq.symm).elim
  have full : (range (k+1)).image f = M :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,card_range,sz])
  intro t ht
  rw [← full] at ht
  obtain ⟨i,hi,eq⟩ := mem_image.mp ht
  exact ⟨6+i,by omega,by have := mem_range.mp hi; omega,eq⟩

/-- The suffix includes e. Its remaining k points are exactly the strict tail. -/
theorem FirstG.partition (g : F.FirstG R W e) (sz : R.card = 24) :
    (R \ W).card = (R.filter (e < ·)).card + 1 ∧
    W.card + (R.filter (e < ·)).card = 23 := by
  have split : R \ W = insert e (R.filter (e < ·)) := by
    ext i
    rw [g.prefix_eq,mem_sdiff,mem_filter,mem_insert,mem_filter]
    constructor
    · rintro ⟨ir,no⟩
      rcases lt_trichotomy i e with lt | eq | gt
      · exact (no ⟨ir,lt⟩).elim
      · exact .inl eq
      exact .inr ⟨ir,gt⟩
    rintro (rfl | ⟨ir,gt⟩)
    · exact ⟨g.er,fun h => h.2.false⟩
    exact ⟨ir,fun h => gt.asymm h.2⟩
  have count : (R \ W).card = (R.filter (e < ·)).card + 1 := by
    rw [split,card_insert_of_notMem (by simp)]
  refine ⟨count,?_⟩
  rw [card_sdiff_of_subset g.sub] at count
  omega

/-- Glue the three ordered runs. Only the right-hand junction overlaps,
at the last rejected point z, which may coincide with e. -/
theorem FirstG.assemble (g : F.FirstG R W e) (w : F.Witnesses K R)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (sz : R.card = 24)
    (tail : (R.filter (e < ·)).card = k)
    (rangeG : AdmissibleG k (F.high W).card) :
    ∃ D : ContactG k (F.high W).card,
      D.S = S ∧ HEq D.F F ∧ D.K = K ∧ D.R = R ∧ D.W = W ∧ D.q 6 = e := by
  obtain ⟨len,add⟩ := g.partition sz
  rw [tail] at len add
  obtain ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩ := g.path w
  obtain ⟨v,hv,mx⟩ := W.exists_max_image id ⟨p,hp⟩
  change ∀ t ∈ W, t ≤ v at mx
  obtain ⟨fall,fin⟩ := g.separation w gp avoid cup hx ha hb hd hp hv (mx _ hp)
  obtain ⟨U,hu,t,tk,us,uc,span⟩ := w.retained (g.sub hv)
  have te := fin U hu t tk us uc span
  have em : e ∈ R \ W := mem_sdiff.mpr ⟨g.er,fun he => (g.early _ he).false⟩
  obtain ⟨z,hz,mz⟩ := (R \ W).exists_max_image id ⟨e,em⟩
  have midSpan : Between (R \ W) e z := by
    refine ⟨em,hz,fun i hi => ⟨?_,mz i hi⟩⟩
    obtain ⟨ir,iw⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun lt => iw (by rw [g.prefix_eq]; exact mem_filter.mpr ⟨ir,lt⟩)
  obtain ⟨l,hl,lv,lt⟩ := Run.make (l := 0) (r := 5) us (by decide) span
  obtain ⟨m,hm,me,mz'⟩ := Run.make (l := 6) (r := 6+k)
    (by omega : (R \ W).card = 6+k-6+1) (by omega) midSpan
  obtain ⟨u,uz,um,uo,ut⟩ := piece w (mem_sdiff.mp hz).1
  let q := fun i : ℕ => if i ≤ 5 then l i else if i ≤ 6+k then m i else u (i-(6+k))
  have left : ∀ i, i ≤ 5 → q i = l i := fun _ h => ite_eq_left h
  have mid : ∀ i, 6 ≤ i → i ≤ 6+k → q i = m i := by
    intro i li hi
    simp [q,show ¬ i ≤ 5 by omega,hi]
  have right : ∀ i, 6+k ≤ i → q i = u (i-(6+k)) := by
    intro i hi
    rcases hi.eq_or_lt with rfl | gt
    · rw [mid _ (by omega) le_rfl,mz',Nat.sub_self,uz]
    simp [q,show ¬ i ≤ 5 by omega,gt.not_ge]
  have zero : q 0 = v := (left 0 (by decide)).trans lv
  have six : q 6 = e := (mid 6 le_rfl (by omega)).trans me
  have run : Run q (R \ W) 6 (6+k) := hm.replace mid
  have adj : ∀ i, i < 6+k+5 → q i < q (i+1) := by
    intro i hi
    by_cases small : i < 5
    · rw [left _ small.le,left _ (by omega)]
      exact hl.lt _ _ (by omega) (by omega) (by omega)
    by_cases last : i = 5
    · subst i
      rw [left _ le_rfl,lt,six]
      exact te
    by_cases middle : i < 6+k
    · exact run.lt _ _ (by omega) (by omega) (by omega)
    rw [right _ (by omega),right _ (by omega)]
    exact uo _ _ (by omega) (by omega)
  have mono : ∀ i j, i < j → j ≤ 6+k+5 → q i < q j := by
    intro i j ij hi
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (show i ≤ j by omega).eq_or_lt with rfl | lt'
      · exact adj _ (by omega)
      exact (ih lt' (by omega)).trans (adj _ (by omega))
  have kept : ∀ i, (1 ≤ i ∧ i ≤ 5) ∨ (6+k < i ∧ i ≤ 6+k+5) → q i ∈ K := by
    rintro i (⟨li,hi⟩ | ⟨li,hi⟩)
    · rw [left i hi]
      exact (mem_insert.mp (hu (hl.mem i (by omega) hi))).resolve_left
        (lv.symm.trans_lt (hl.lt 0 i le_rfl (by omega) hi)).ne'
    rw [right _ li.le]
    exact um _ (by omega) (by omega)
  have cov : ∀ t ∈ R, q 6 ≤ t → ∃ i, 6 ≤ i ∧ i ≤ 6+k ∧ q i = t := by
    rw [six]
    intro t tr et
    exact coverG run len _ (mem_sdiff.mpr ⟨tr,fun tw => et.not_gt (g.early _ tw)⟩)
  have cups : ∀ i j r, i < j → j < r → r ≤ 6+k+5 →
      (r ≤ 5 ∨ 6+k ≤ i) → F.turn true (q i) (q j) (q r) := by
    rintro i j r ij jr hr (lo | hi)
    · rw [left _ (by omega),left _ (by omega),left _ lo]
      exact hl.turn uc ij jr (by omega) lo
    rw [right _ hi,right _ (by omega),right _ (by omega)]
    exact ut _ _ _ (by omega) (by omega) (by omega)
  let D : ContactG k (F.high W).card :=
    ⟨S,gp,avoid,F,K,R,W,w,sz,by omega,rfl,rangeG,q,by rw [six]; exact g,
      by rw [six]; exact tail,by rw [zero]; exact hv,
      fun i hi => (mx i hi).trans_eq zero.symm,mono,kept,
      fun i li hi => (mem_sdiff.mp (run.mem i li hi)).1,cov,cups,
      by rw [zero,six]; exact fall, by rw [six]; exact ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩⟩
  exact ⟨D,rfl,HEq.rfl,rfl,rfl,rfl,six⟩

/-- The arithmetic bounds and the contact come from the same 24 rejections. -/
theorem Witnesses.contactG (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (sz : R.card = 24) :
    ∃ k h : ℕ, 0 ≤ k ∧ k ≤ 18 ∧ max 1 (23 - k - 20) ≤ h ∧ h ≤ min 11 (23 - k - 4) ∧
      ∃ D : ContactG k h, D.S = S ∧ HEq D.F F ∧ D.K = K ∧ D.R = R := by
  obtain ⟨e,W,g⟩ := w.firstG gp avoid term sz
  obtain ⟨five,lower,upper⟩ := g.counts w gp avoid
  have small := g.high_bound w gp avoid
  have sum := (g.partition sz).2
  have bounds : AdmissibleG (R.filter (e < ·)).card (F.high W).card := by
    unfold AdmissibleG
    omega
  obtain ⟨D,s,frame,kept,rejected,_,_⟩ := g.assemble w gp avoid sz rfl bounds
  exact ⟨_,_,Nat.zero_le _,bounds.1,bounds.2.1,bounds.2.2,D,s,frame,kept,rejected⟩

end Frame
end ES7

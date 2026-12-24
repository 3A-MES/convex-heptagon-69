import ES7.Contact

/-! First endpoint, separation and the high-count case for a prefix of any size.
This file uses Ali Uyar's ES7 project at 446dcfe6. -/

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ}
  {e x a b d p v : ℝ}

/-- The whole prefix, not an arbitrary thinning. -/
structure FirstG (F : Frame S) (R W : Finset ℝ) (e : ℝ) : Prop where
  endpoint : e ∈ F.endpoints R
  first : ∀ t ∈ F.endpoints R, e ≤ t
  prefix_eq : W = R.filter (· < e)
  no : ¬ F.Has true W 6

theorem Witnesses.firstG (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (sz : R.card = 24) :
    ∃ e W, F.FirstG R W e := by
  have has : F.Has true R 6 := by
    by_contra no
    have := w.truncation gp avoid term no
    omega
  obtain ⟨i,hi,ei⟩ := has.ends (by decide)
  obtain ⟨e,he,me⟩ := exists_min_image (F.endpoints R) id
    ⟨i,mem_endpoints.mpr ⟨hi,ei⟩⟩
  refine ⟨e,R.filter (· < e),he,me,rfl,?_⟩
  intro h
  obtain ⟨j,hj,ej⟩ := h.ends (by decide)
  exact (mem_filter.mp hj).2.not_ge
    (me j (mem_endpoints.mpr ⟨(mem_filter.mp hj).1,ej.mono (filter_subset _ _)⟩))

namespace FirstG

theorem er (g : F.FirstG R W e) : e ∈ R := (mem_endpoints.mp g.endpoint).1

theorem sub (g : F.FirstG R W e) : W ⊆ R := by
  rw [g.prefix_eq]
  exact filter_subset _ _

theorem early (g : F.FirstG R W e) : ∀ t ∈ W, t < e := by
  rw [g.prefix_eq]
  exact fun _ ht => (mem_filter.mp ht).2

theorem path (g : F.FirstG R W e) (w : F.Witnesses K R) :
    ∃ x ∈ W, ∃ a ∈ W, ∃ b ∈ W, ∃ d ∈ W, ∃ p ∈ W, F.Path6 true x a b d p e := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩ := end_path w.sub (mem_endpoints.mp g.endpoint).2
  have de := cup.lef.trans cup.lfg
  have be := cup.lde.trans de
  have ae := cup.lbd.trans be
  rw [g.prefix_eq]
  exact ⟨x,mem_filter.mpr ⟨hx,cup.lab.trans ae⟩,a,mem_filter.mpr ⟨ha,ae⟩,
    b,mem_filter.mpr ⟨hb,be⟩,d,mem_filter.mpr ⟨hd,de⟩,p,mem_filter.mpr ⟨hp,cup.lfg⟩,cup⟩

theorem ends (g : F.FirstG R W e) (w : F.Witnesses K R) :
    F.Ends true (insert e W) 6 e := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩ := g.path w
  have st : W ⊆ insert e W := subset_insert _ _
  exact cup.toEnd (st hx) (st ha) (st hb) (st hd) (st hp) (mem_insert_self _ _)

/-- The penultimate vertex is high. The least high vertex has four distinct
strict predecessors in its five-cup. Minimality makes all four low. -/
theorem counts (g : F.FirstG R W e) (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) :
    5 ≤ W.card ∧ max 1 (W.card - 20) ≤ (F.high W).card ∧
      (F.high W).card ≤ W.card - 4 := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,p,hp,cup⟩ := g.path w
  have pos := card_pos.mpr (show (F.high W).Nonempty from
    ⟨p,cup.high_before hx ha hb hd hp⟩)
  obtain ⟨y,hy,my⟩ := exists_min_image (F.high W) id (card_pos.mp pos)
  obtain ⟨A,sa,la,_,ya,ma⟩ := (mem_high.mp hy).2
  have lows : A.erase y ⊆ W \ F.high W := by
    intro i hi
    obtain ⟨ne,ia⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨sa ia,fun h => ne ((ma i ia).antisymm (my i h))⟩
  have lower := high_count w gp avoid g.sub
  have upper := card_le_card lows
  have subH : F.high W ⊆ W := fun _ h => (mem_high.mp h).1
  rw [card_erase_of_mem ya,la,card_sdiff_of_subset subH] at upper
  have := card_le_card sa
  omega

/-- Strict separation fact used in the proof of Falls. The alternative
turn would replace e by v, giving a forbidden earlier endpoint. -/
theorem before_turn (g : F.FirstG R W e) (w : F.Witnesses K R)
    (gp : GeneralPosition S) (cup : F.Path6 true x a b d p e)
    (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hd : d ∈ W) (hp : p ∈ W)
    (hv : v ∈ W) (pv : p < v) : F.turn true p v e := by
  have vq := w.sub (g.sub hv)
  have ve := g.early _ hv
  rcases turn_cases gp true cup.mf vq cup.mg pv ve with pos | neg
  · exact pos
  exact (g.no ((cup.replace gp vq pv ve neg).toEnd hx ha hb hd hp hv).has).elim

/-- Neither maximality of v nor membership of v in the high set is needed.
In particular the equality case p = v is included. -/
theorem separation (g : F.FirstG R W e) (w : F.Witnesses K R)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (cup : F.Path6 true x a b d p e)
    (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hd : d ∈ W) (hp : p ∈ W)
    (hv : v ∈ W) (pv : p ≤ v) :
    F.Falls v e ∧ ∀ U ⊆ insert v K, ∀ t ∈ K,
      U.card = 6 → F.chain true U → Between U v t → t < e := by
  have ord : v ∉ F.endpoints W := fun h => g.no (mem_endpoints.mp h).2.has
  have fall := (w.subset g.sub).falls gp avoid cup hx ha hb hd hp hv pv (g.early _ hv) ord
  refine ⟨fall,?_⟩
  intro U hu t tk sz ch sp
  rcases lt_trichotomy t e with lt | eq | gt
  · exact lt
  · exact (disjoint_left.mp w.disj tk (eq.symm ▸ g.er)).elim
  have uq := Subset.trans hu (insert_subset (w.sub (g.sub hv)) w.bal.1)
  exact ((chord gp avoid uq sz ch sp (w.sub g.er) (g.early _ hv) gt).flip
    (fall t (w.bal.1 tk) gt)).elim

/-- Uyar's m = 16 selection needs no lower bound of 23 on the prefix.
The retained cup on the left is the one at the last *high* vertex. -/
theorem high_bound (g : F.FirstG R W e) (w : F.Witnesses K R)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) : (F.high W).card < 12 := by
  by_contra! h
  have we := w.subset (insert_subset g.er g.sub)
  have sm : ({e} : Finset ℝ) ⊆ insert e W := singleton_subset_iff.mpr (mem_insert_self _ _)
  have span : Between {e} e e := by simp [Between]
  have mc : F.chain true {e} := by
    intro i hi j hj k hk ij _
    simp only [mem_singleton] at hi hj
    exact (ij.ne (hi.trans hj.symm)).elim
  obtain ⟨p,d⟩ := high_selection we gp avoid (subset_insert _ _) g.no g.early (g.ends w)
    (m := 16) (.inr rfl) h sm (by simp) span mc (by simp)
  exact H12.excluded (d.model gp avoid we)

end FirstG
end ES7.Frame

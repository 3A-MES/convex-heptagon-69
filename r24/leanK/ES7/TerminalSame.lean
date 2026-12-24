import ES7.SelMake
import ES7.ArmY

/-! # La cota terminal para los dos tipos de cadena

Uyar prueba (T24) que un conjunto sin cinco-cadenas de un color, cuyo último punto empieza una
del **otro** color, tiene como mucho 23 puntos. Aquí se añade el caso del **mismo** color, a
partir de las fórmulas S con 24 puntos y 4 a 11 altos y de la fórmula Y con 12 altos. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K W : Finset ℝ} {c : Bool} {a : ℝ}

/-- Las fórmulas que hacen falta para la cota terminal del mismo color. -/
structure SameUnsat : Prop where
  s : ∀ h, 4 ≤ h → h ≤ 11 → Sym.Unsat (GenM.blocks ⟨.S,24,h⟩)
  y : Sym.Unsat (GenA.blocks ⟨false,12⟩)

/-- Doce puntos de un conjunto sin cinco-cadenas de color `c` que terminan una del otro color, y
el último empieza una de color `c`: es un brazo. -/
theorem arm (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (bal : F.Balanced K) (wk : W ⊆ K)
    (ha : a ∈ W) (mx : ∀ i ∈ W, i ≤ a) (st : F.Starts c K 5 a) (no : ¬ F.Has c W 5)
    {H : Finset ℝ} (hw : H ⊆ W) (h12 : 12 ≤ H.card) (he : ∀ i ∈ H, F.Ends (!c) W 5 i) :
    Nonempty (ArmY 12) := by
  obtain ⟨H',hh,cH⟩ := exists_subset_card_eq h12
  obtain ⟨f,fH,fm⟩ := exists_min_image H' id (card_pos.mp (by omega))
  obtain ⟨T,ts,tl,tc,fT,tm⟩ := he f (hh fH)
  obtain ⟨t,ht,mt⟩ := exists_min_image T id ⟨f,fT⟩
  obtain ⟨U,us,ul,uc,aU,um⟩ := st
  obtain ⟨v,hv,mv⟩ := exists_max_image U id ⟨a,aU⟩
  obtain ⟨pT,rT,_,eT⟩ := Run.make (l := 0) (r := 4) (by omega) (by omega)
    (show Between T t f from ⟨ht,fT,fun i hi => ⟨mt i hi,tm i hi⟩⟩)
  obtain ⟨pU,rU,eU,_⟩ := Run.make (l := 16) (r := 20) (by omega) (by omega)
    (show Between U a v from ⟨aU,hv,fun i hi => ⟨um i hi,mv i hi⟩⟩)
  have aH : ∀ i ∈ H', i < a := by
    intro i hi
    refine (mx i (hw (hh hi))).lt_of_ne ?_
    rintro rfl
    exact bal.disjoint gp ((he i (hh hi)).mono wk) ⟨U,us,ul,uc,aU,um⟩
  let q : ℕ → ℝ := fun i => if i ≤ 3 then pT i else if i ≤ 15 then listed H' (i-4) else pU i
  have q1 : ∀ i, i ≤ 3 → q i = pT i := fun i h => by simp only [q,h,ite_true]
  have q2 : ∀ i, 4 ≤ i → i ≤ 15 → q i = listed H' (i-4) := fun i h h' => by
    simp only [q,show ¬ i ≤ 3 by omega,h',ite_true,ite_false]
  have q3 : ∀ i, 16 ≤ i → q i = pU i := fun i h => by
    simp only [q,show ¬ i ≤ 3 by omega,show ¬ i ≤ 15 by omega,ite_false]
  have m2 : ∀ i, 4 ≤ i → i ≤ 15 → q i ∈ H' := fun i h h' => by
    rw [q2 i h h']; exact listed_mem (by omega)
  have b1 : ∀ i, i ≤ 3 → q i < f := fun i h => by
    rw [q1 i h,← eT]; exact rT.lt i 4 (by omega) (by omega) le_rfl
  have cf : q 4 = f := by
    obtain ⟨i,hi,e⟩ := listed_onto fH
    refine le_antisymm ?_ (fm _ (m2 4 (by omega) (by omega)))
    rw [q2 4 (by omega) (by omega),← e]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    exact (listed_lt (show 4-4 < i by omega) hi).le
  have ca : q 16 = a := by rw [q3 16 le_rfl,eU]
  have low : ∀ i, i ≤ 16 → q i ∈ W := by
    intro i hi
    by_cases i1 : i ≤ 3
    · rw [q1 i i1]; exact ts (rT.mem i (by omega) (by omega))
    by_cases i2 : i ≤ 15
    · exact hw (hh (m2 i (by omega) i2))
    rw [show i = 16 by omega,ca]; exact ha
  have up : ∀ i j, i < j → j < 21 → q i < q j := by
    intro i j ij hj
    by_cases j1 : j ≤ 3
    · rw [q1 i (by omega),q1 j j1]; exact rT.lt i j (by omega) ij (by omega)
    by_cases j2 : j ≤ 15
    · by_cases i1 : i ≤ 3
      · exact (b1 i i1).trans_le (fm _ (m2 j (by omega) j2))
      rw [q2 i (by omega) (by omega),q2 j (by omega) j2]
      exact listed_lt (by omega) (by omega)
    have aj : a ≤ q j := by
      rw [q3 j (by omega)]; exact um _ (rU.mem j (by omega) (by omega))
    by_cases i1 : i ≤ 3
    · exact ((b1 i i1).trans (aH f fH)).trans_le aj
    by_cases i2 : i ≤ 15
    · exact (aH _ (m2 i (by omega) i2)).trans_le aj
    rw [q3 i (by omega),q3 j (by omega)]; exact rU.lt i j (by omega) ij (by omega)
  have sub : W ∪ U ⊆ K := union_subset wk us
  exact ⟨{
    S := S, gp := gp, avoid := avoid, F := F, V := W ∪ U, bal := bal.sub sub, c := !c, q := q
    mem := by
      intro i hi
      by_cases h : i ≤ 16
      · exact mem_union_left _ (low i h)
      rw [q3 i (by omega)]; exact mem_union_right _ (rU.mem i (by omega) (by omega))
    up := up
    high := fun i h h' => (he _ (hh (m2 i h (by omega)))).mono subset_union_left
    noCap := by
      intro j hj e
      rw [Bool.not_not] at e
      obtain ⟨X,xs,sz,ch,jx,mm⟩ := e
      refine no ⟨X,fun i hi => ?_,sz,ch⟩
      rcases mem_union.mp (xs hi) with h | h
      · exact h
      have ia : i = a := le_antisymm ((mm i hi).trans (mx _ (low j (by omega)))) (um i h)
      exact ia ▸ ha
    starts := by
      rw [Bool.not_not]
      show F.Starts c (W ∪ U) 5 (q 16)
      rw [ca]
      exact ⟨U,subset_union_right,ul,uc,aU,um⟩
    early := by
      intro i j k ij jk k5
      have e : ∀ x, x < 5 → q x = pT x := fun x hx => by
        by_cases h : x ≤ 3
        · exact q1 x h
        rw [show x = 4 by omega,cf,eT]
      rw [e i (by omega),e j (by omega),e k k5]
      exact tc _ (rT.mem i (by omega) (by omega)) _ (rT.mem j (by omega) (by omega))
        _ (rT.mem k (by omega) (by omega)) (rT.lt i j (by omega) ij (by omega))
        (rT.lt j k (by omega) jk (by omega))
    late := by
      intro i j k hi ij jk hk
      rw [Bool.not_not,q3 i (by omega),q3 j (by omega),q3 k (by omega)]
      exact uc _ (rU.mem i (by omega) (by omega)) _ (rU.mem j (by omega) (by omega))
        _ (rU.mem k (by omega) (by omega)) (rU.lt i j (by omega) ij (by omega))
        (rU.lt j k (by omega) jk (by omega)) }⟩

/-- Veinticuatro puntos sin cinco-cadenas de color `c`: el último no empieza ninguna. -/
theorem same_last (u : SameUnsat) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (bal : F.Balanced K) (wk : W ⊆ K) (sz : W.card = 24) (no : ¬ F.Has c W 5)
    (ha : a ∈ W) (mx : ∀ i ∈ W, i ≤ a) (st : F.Starts c K 5 a) : False := by
  classical
  let H := W.filter (F.Ends (!c) W 5)
  have hw : H ⊆ W := filter_subset _ _
  have hm : ∀ i ∈ W, i ∈ H ↔ F.Ends (!c) W 5 i := fun i hi =>
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
  have lowc : (W \ H).card ≤ 20 := by
    have sub : W \ H ⊆ W := sdiff_subset
    have n1 : ¬ F.Has c (W \ H) 5 := fun h => no (h.mono sub)
    have n2 : ¬ F.Has (!c) (W \ H) 5 := fun h => by
      obtain ⟨i,hi,e⟩ := h.ends (by decide)
      exact (mem_sdiff.mp hi).2 ((hm i (sub hi)).mpr (e.mono sub))
    exact cup_cap gp (Subset.trans sub (Subset.trans wk bal.1)) 3 3 n1 n2
  rw [card_sdiff_of_subset hw,sz] at lowc
  rcases Nat.lt_or_ge H.card 12 with small | big
  · obtain ⟨D⟩ := selS gp avoid bal (c := !c) wk ha mx (by simpa using st) (by simpa using no) sz
      ⟨H,hw,rfl,hm⟩ (by decide) (by omega)
    obtain ⟨v,hv⟩ := D.realise
    exact u.s H.card (by omega) (by omega) v hv
  obtain ⟨D⟩ := arm gp avoid bal wk ha mx st no hw big fun i hi => (hm i (hw hi)).mp hi
  obtain ⟨v,hv⟩ := D.realise
  exact u.y v hv

/-- **Cota terminal para los dos tipos.** `term` es la de Uyar (T24). -/
theorem terminal_any (u : SameUnsat) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) : F.TerminalAny := by
  intro K bal T sub c no x hx h
  by_contra! big
  obtain ⟨W,xw,wt,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; decide : ({x} : Finset ℝ).card ≤ 24) big
  have wx := singleton_subset_iff.mp xw
  have wk := Subset.trans wt sub
  have noW : ¬ F.Has c W 5 := fun h => no (h.mono wt)
  have other : ∀ d, d ≠ c → ¬ F.Has (!d) T 5 := fun d ne => by
    rwa [show (!d) = c from (Bool.eq_not.mpr ne.symm).symm]
  rcases h with ⟨mx,d,st⟩ | ⟨mn,d,en⟩
  · by_cases dc : d = c
    · exact same_last u gp avoid bal wk sz noW wx (fun i hi => mx i (wt hi)) (dc ▸ st)
    have := term K bal T sub d (other d dc) x hx (.inl ⟨mx,st⟩)
    omega
  by_cases dc : d = c
  · subst dc
    -- reflexión: el primer punto pasa a ser el último
    obtain ⟨U,hu,ul,ch,xu,mm⟩ := en
    refine same_last u (S := S.image mirror) (F := F.reverse) (K := K.image Neg.neg)
      (W := W.image Neg.neg) (c := d) (a := -x) gp.mirror (mirror_avoid avoid)
      ⟨image_mono Neg.neg bal.1,fun e h => bal.2 e (reverse_has h)⟩ (image_mono Neg.neg wk)
      (by rw [card_image_of_injective _ neg_injective,sz]) (fun h => noW (reverse_has h))
      (mem_image_of_mem _ wx) ?_ ?_
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact neg_le_neg (mn j (wt hj))
    refine ⟨U.image Neg.neg,image_mono Neg.neg hu,by rw [card_image_of_injective _ neg_injective,ul],
      reverse_chain ch,mem_image_of_mem _ xu,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mm _ hj)
  have := term K bal T sub d (other d dc) x hx (.inr ⟨mn,en⟩)
  omega

end ES7

#print axioms ES7.terminal_any

import ES7.Reflect45

/-! # Un conjunto equilibrado tiene como mucho 44 puntos, a partir de las refutaciones (camino a 69)

`no45`: con 45 puntos, sea `s` el último punto que empieza una cadena (color `c`) y `f` el primero
que termina una (color `e`). Por el recuento, si no se aplica el lema A ni su versión de la
derecha, |TT c| = 22, |TT !c| = 23, |RR e| = 22, |RR !e| = 23 y W no tiene puntos en [zz d, yy d].
Entonces `e = c` (`ends_same`) y queda el caso F (`caseF`), que excluyen las fórmulas F, o las de
marcas si hay siete marcas o más. `kept44` pasa a cualquier tamaño con `Ctx.mono`.

Las refutaciones (`Refs45`) son hipótesis: aquí solo hay combinatoria. No es un resultado. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- El caso F con siete marcas o más es una configuración de marcas. -/
theorem FCfg.marks {c : Bool} {a b k : ℕ} (h : FCfg F K c a b k) : MarksCfg F K (!c) (a + b + 1) a := by
  obtain ⟨T,Mk,Ps,y,f,s,tk,mk,_,tc,mc,_,yT,mx,yst,no,pass,hi,mks,_⟩ := h
  refine ⟨T,Mk,y,tk,mk,tc,mc,yT,mx,yst,fun i h => by simpa using no i h,pass,hi,fun i h => ?_⟩
  obtain ⟨lt,e,st⟩ := mks i h
  exact ⟨lt,by simpa using e,by simpa using st⟩

/-- **La regla de alternancia para los puntos de paso exteriores** (idea de Codex). Entre las marcas no hay cadenas de
cuatro (`Refs45.clean`), y tampoco entre los puntos de paso posteriores a `zz !c`, que son las marcas del conjunto
reflejado. Un punto de paso que va detrás de un alto va detrás de `zz !c`. -/
theorem markRule_of_sides {c : Bool} (X : Ctx F K) (R : Refs45) (ne : (PP F K (!c)).Nonempty)
    (tt : (TT F K (!c)).card = 23) (rr : (RR F K (!c)).card = 23) (q : (PP F K (!c)).card ≤ 11) :
    MarkRule F K (!c) (TT F K (!c)) (PP F K c) (yy F K (!c)) := by
  have left : ¬ F.Has c ((PP F K c).filter (· < yy F K (!c))) 4 := R.clean _ _ _ X c ne tt q
  have right : ¬ F.Has c ((PP F K c).filter (zz F K (!c) < ·)) 4 := by
    have h := R.clean _ _ _ X.reverse c
      (card_pos.mp (by rw [card_PP_rev]; exact card_pos.mpr ne))
      (by rw [card_TT_rev]; exact rr) (by rw [card_PP_rev]; exact q)
    have eq : (PP F.reverse (K.image Neg.neg) c).filter (· < yy F.reverse (K.image Neg.neg) (!c)) =
        ((PP F K c).filter (zz F K (!c) < ·)).image Neg.neg := by
      rw [PP_rev,yy_rev]
      ext i
      obtain ⟨j,rfl⟩ : ∃ j : ℝ, i = -j := ⟨-i,(neg_neg i).symm⟩
      simp only [mem_filter,mem_image_neg,neg_neg,neg_lt_neg_iff]
    rwa [eq,reverse_has_iff] at h
  have sub : PP F K c ⊆ F.Q := Subset.trans (PP_sub c) X.bal.1
  intro i hi j hj k hk l hl ij jk kl gate
  rcases gate with ly | late
  · exact turn_of_no4 (M := (PP F K c).filter (· < yy F K (!c))) X.gp
      (Subset.trans (filter_subset _ _) sub) (by simpa using left)
      (mem_filter.mpr ⟨hi,((ij.trans jk).trans kl).trans ly⟩) (mem_filter.mpr ⟨hj,(jk.trans kl).trans ly⟩)
      (mem_filter.mpr ⟨hk,kl.trans ly⟩) (mem_filter.mpr ⟨hl,ly⟩) ij jk kl
  have zi : zz F K (!c) < i := by
    by_contra bad
    apply late
    intro w hw ew
    have wP := X.TT_pass (!c) hw ew
    exact ((le_of_not_gt bad).trans (X.zz_le_PP (!c) ne wP)).lt_of_ne fun eq =>
      X.clash (mem_PP.mp hi).2.1 (eq.symm ▸ (mem_PP.mp wP).2.2)
  exact turn_of_no4 (M := (PP F K c).filter (zz F K (!c) < ·)) X.gp
    (Subset.trans (filter_subset _ _) sub) (by simpa using right)
    (mem_filter.mpr ⟨hi,zi⟩) (mem_filter.mpr ⟨hj,zi.trans ij⟩) (mem_filter.mpr ⟨hk,(zi.trans ij).trans jk⟩)
    (mem_filter.mpr ⟨hl,((zi.trans ij).trans jk).trans kl⟩) ij jk kl

namespace Ctx
variable (X : Ctx F K)
include X

theorem RR_card (d : Bool) (ne : (PP F K d).Nonempty) :
    (RR F K d).card = ((VV F K).filter (zz F K d ≤ ·)).card + (PP F K d).card := by
  rw [← card_union_of_disjoint ((X.PP_VV d).mono_left (filter_subset _ _))]
  congr 1
  ext i
  simp only [RR,mem_filter,mem_union]
  constructor
  · rintro ⟨h | h,le⟩
    · exact .inl ⟨h,le⟩
    · exact .inr h
  rintro (⟨h,le⟩ | h)
  · exact ⟨.inl h,le⟩
  exact ⟨.inr h,X.zz_le_PP d ne h⟩

theorem count_c (c : Bool) : (UU F K).card + (VV F K).card + (PP F K c).card + (PP F K (!c)).card =
    K.card + (WW F K).card := by
  have := X.count
  cases c <;> simp only [Bool.not_true,Bool.not_false] <;> omega

/-- U = (U ∩ (≤ s)) ∪ (W ∩ (> s)) cuando `s` es el último de (U ∪ P c) \ W. -/
theorem u_count (c : Bool) (ne : (PP F K c).Nonempty) {s : ℝ} (ys : yy F K c = s) :
    (UU F K).card + (PP F K c).card = (TT F K c).card + ((WW F K).filter (s < ·)).card := by
  have tc := X.TT_card c ne
  have split := card_filter_add_card_filter_not (s := UU F K) (fun i => i ≤ yy F K c)
  have eq : (UU F K).filter (fun i => ¬ i ≤ yy F K c) = (WW F K).filter (s < ·) := by
    ext i
    simp only [mem_filter,not_le]
    constructor
    · rintro ⟨h,lt⟩
      exact ⟨X.after_yy c ne (mem_union_left _ h) lt,by rwa [ys] at lt⟩
    rintro ⟨h,lt⟩
    exact ⟨WW_UU h,by rwa [ys]⟩
  rw [eq] at split
  omega

/-- V = (V ∩ (≥ f)) ∪ (W ∩ (< f)) cuando `f` es el primero de (V ∪ P c) \ W. -/
theorem v_count (c : Bool) (ne : (PP F K c).Nonempty) {f : ℝ} (zf : zz F K c = f) :
    (VV F K).card + (PP F K c).card = (RR F K c).card + ((WW F K).filter (· < f)).card := by
  have rc := X.RR_card c ne
  have split := card_filter_add_card_filter_not (s := VV F K) (fun i => zz F K c ≤ i)
  have eq : (VV F K).filter (fun i => ¬ zz F K c ≤ i) = (WW F K).filter (· < f) := by
    ext i
    simp only [mem_filter,not_le]
    constructor
    · rintro ⟨h,lt⟩
      exact ⟨X.before_zz c ne (mem_union_left _ h) lt,by rwa [zf] at lt⟩
    rintro ⟨h,lt⟩
    exact ⟨WW_VV h,by rwa [zf]⟩
  rw [eq] at split
  omega

/-- El último comienzo `s`, de color `c`, con |TT !c| = 23: `yy c = s`, `yy !c < s` y `s` es punto de
paso de color `c`. -/
theorem s_facts (sz : K.card = 45) {s : ℝ} {c : Bool} (hs : s ∈ K) (st : F.Starts c K 5 s)
    (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s) (t2 : (TT F K (!c)).card = 23) :
    yy F K c = s ∧ yy F K (!c) < s ∧ s ∈ PP F K c := by
  have ne := X.pne (by omega)
  obtain ⟨ys,sLS⟩ := X.yy_last hs st last
  have yle : yy F K (!c) ≤ s := by
    obtain ⟨d,h⟩ := X.LS_starts (X.yy_mem (!c) (ne (!c)))
    exact last _ (X.TT_sub _ (X.yy_TT (!c) (ne (!c)))) d h
  have ylt : yy F K (!c) < s := by
    refine lt_of_le_of_ne yle fun h => ?_
    have := X.TT_same (!c) (ne (!c)) (by rw [h]; simpa using st)
    omega
  refine ⟨ys,ylt,?_⟩
  rcases mem_union.mp (mem_sdiff.mp sLS).1 with u | p
  · exact absurd (X.le_yy (!c) (ne (!c)) (mem_sdiff.mpr ⟨mem_union_left _ u,(mem_sdiff.mp sLS).2⟩))
      (not_le.mpr ylt)
  exact p

theorem last_rev {f : ℝ} (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i) :
    ∀ i ∈ K.image Neg.neg, ∀ d, F.reverse.Starts d (K.image Neg.neg) 5 i → i ≤ -f := by
  intro i hi d st
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (first j hj d (by simpa using reverse_starts.mp st))

/-- El primer final `f`, de color `e`, con |RR !e| = 23: `zz e = f`, `f < zz !e` y `f` es punto de
paso de color `e`. Es `s_facts` del conjunto reflejado. -/
theorem f_facts (sz : K.card = 45) {f : ℝ} {e : Bool} (hf : f ∈ K) (en : F.Ends e K 5 f)
    (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i) (r2 : (RR F K (!e)).card = 23) :
    zz F K e = f ∧ f < zz F K (!e) ∧ f ∈ PP F K e := by
  obtain ⟨ys,ylt,sP⟩ := X.reverse.s_facts (by rw [card_image_of_injective _ neg_injective,sz])
    (mem_image_of_mem _ hf) (reverse_starts.mpr (by simpa using en)) (X.last_rev first)
    (by rw [card_TT_rev,r2])
  rw [yy_rev] at ys ylt
  exact ⟨neg_inj.mp ys,neg_lt_neg_iff.mp ylt,by simpa using mem_PP_rev.mp sP⟩

theorem f_lt_s (sz : K.card = 45) {s f : ℝ} {c : Bool} (sP : s ∈ PP F K c)
    (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i) (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s) :
    f < s := by
  have ne := X.pne (by omega)
  obtain ⟨g,hg⟩ := ne (!c)
  have g1 : f ≤ g := first g (PP_sub _ hg) (!c) (mem_PP.mp hg).2.1
  have g2 : g ≤ s := last g (PP_sub _ hg) (!c) (mem_PP.mp hg).2.2
  refine lt_of_le_of_ne (g1.trans g2) fun h => ?_
  have gs : g = s := le_antisymm g2 (h ▸ g1)
  exact X.clash (mem_PP.mp sP).2.1 (gs ▸ (mem_PP.mp hg).2.2)

/-- Si el primer final y el último comienzo tuvieran colores distintos, sobraría un punto. -/
theorem ends_same (sz : K.card = 45) {s f : ℝ} {c e : Bool}
    (hs : s ∈ K) (st : F.Starts c K 5 s) (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s)
    (hf : f ∈ K) (en : F.Ends e K 5 f) (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i)
    (t1 : (TT F K c).card = 22) (t2 : (TT F K (!c)).card = 23)
    (r1 : (RR F K e).card = 22) (r2 : (RR F K (!e)).card = 23) : e = c := by
  have ne := X.pne (by omega)
  obtain ⟨ys,_,sP⟩ := X.s_facts sz hs st last t2
  obtain ⟨zf,_,_⟩ := X.f_facts sz hf en first r2
  have fs := X.f_lt_s sz sP first last
  by_contra h
  have he : e = !c := Bool.eq_not.mpr h
  rw [he] at zf r1
  have uc := X.u_count c (ne c) ys
  have vc := X.v_count (!c) (ne (!c)) zf
  have two : ((WW F K).filter (s < ·)).card + ((WW F K).filter (· < f)).card ≤ (WW F K).card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun i _ h1 h2 => lt_asymm (fs.trans h1) h2)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have cnt := X.count_c c
  omega

theorem first_rev {s : ℝ} (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s) :
    ∀ i ∈ K.image Neg.neg, ∀ d, F.reverse.Ends d (K.image Neg.neg) 5 i → -s ≤ i := by
  intro i hi d en
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (last j hj d (by simpa using reverse_ends.mp en))

/-- **La configuración del caso F.** El primer final `f` y el último comienzo `s` son del mismo
color `c`, |TT !c| = |RR !c| = 23 y |P_!c| = |P_c| + 1. El núcleo es TT !c; las a marcas son los
puntos de paso de color `c` anteriores a su último punto y los b posteriores, los que van detrás.
Los que van antes de `zz !c`, el primer final de RR !c, van antes que todos los altos. -/
theorem caseF_cfg (R : Refs45) (sz : K.card = 45) {s f : ℝ} {c : Bool}
    (hs : s ∈ K) (st : F.Starts c K 5 s) (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s)
    (hf : f ∈ K) (en : F.Ends c K 5 f) (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i)
    (t2 : (TT F K (!c)).card = 23) (r2 : (RR F K (!c)).card = 23)
    (pq : (PP F K (!c)).card = (PP F K c).card + 1) (q11 : (PP F K (!c)).card ≤ 11) :
    FCfg F K c ((PP F K c).filter (· < yy F K (!c))).card ((PP F K c).filter (yy F K (!c) < ·)).card
        ((PP F K c).filter (· < zz F K (!c))).card ∧
      ((PP F K c).filter (· < yy F K (!c))).card + ((PP F K c).filter (yy F K (!c) < ·)).card =
        (PP F K c).card ∧
      1 ≤ ((PP F K c).filter (· < yy F K (!c))).card ∧ 1 ≤ ((PP F K c).filter (yy F K (!c) < ·)).card := by
  have ne := X.pne (by omega)
  obtain ⟨ys,ylt,sP⟩ := X.s_facts sz hs st last t2
  obtain ⟨zf,_,fP⟩ := X.f_facts sz hf en first r2
  -- el núcleo TT !c
  set y := yy F K (!c) with hy
  have yT : y ∈ TT F K (!c) := X.yy_TT (!c) (ne (!c))
  have mxT : ∀ i ∈ TT F K (!c), i ≤ y := fun i h => (mem_TT.mp h).2
  have yst : F.Starts (!c) K 5 y := by
    obtain ⟨d,h⟩ := X.LS_starts (X.yy_mem (!c) (ne (!c)))
    by_cases dc : d = c
    · rw [dc] at h
      have := X.TT_same (!c) (ne (!c)) (by simpa using h)
      omega
    rwa [Bool.eq_not.mpr dc] at h
  have noT : ∀ i ∈ TT F K (!c), ¬ F.Ends c K 5 i := fun i h => by simpa using X.TT_ends (!c) h
  have passT : ∀ i ∈ TT F K (!c), F.Ends (!c) K 5 i → F.Starts (!c) K 5 i := fun i h e =>
    (mem_PP.mp (X.TT_pass (!c) h e)).2.2
  have hiT : ((TT F K (!c)).filter (F.Ends (!c) K 5)).card ≤ (PP F K (!c)).card :=
    card_le_card fun i h => X.TT_pass (!c) (mem_filter.mp h).1 (mem_filter.mp h).2
  have notT : ∀ i ∈ PP F K c, i ∉ TT F K (!c) := fun i hi h => by
    rcases mem_union.mp (mem_TT.mp h).1 with u | p
    · exact disjoint_left.mp (X.PP_UU c) u hi
    exact X.clash (mem_PP.mp hi).2.1 (mem_PP.mp p).2.2
  -- marcas y posteriores
  set Mk := (PP F K c).filter (· < y) with hMk
  set Ps := (PP F K c).filter (y < ·) with hPs
  have split : Mk.card + Ps.card = (PP F K c).card := by
    have e1 : (PP F K c).filter (fun i => ¬ i < y) = Ps := by
      ext i
      simp only [hPs,mem_filter,not_lt]
      constructor
      · rintro ⟨h,le⟩
        exact ⟨h,lt_of_le_of_ne le fun e => notT i h (e ▸ yT)⟩
      rintro ⟨h,lt⟩
      exact ⟨h,lt.le⟩
    have := card_filter_add_card_filter_not (s := PP F K c) (fun i => i < y)
    rw [e1] at this
    exact this
  have fy : f < y := by
    obtain ⟨g,hg⟩ := ne (!c)
    have g1 : f ≤ g := first g (PP_sub _ hg) (!c) (mem_PP.mp hg).2.1
    refine lt_of_le_of_ne (g1.trans (X.PP_le_yy (!c) (ne (!c)) hg)) fun e => notT f fP (e ▸ yT)
  have fMk : f ∈ Mk := mem_filter.mpr ⟨fP,fy⟩
  have sPs : s ∈ Ps := mem_filter.mpr ⟨sP,ylt⟩
  refine ⟨?_,split,card_pos.mpr ⟨f,fMk⟩,card_pos.mpr ⟨s,sPs⟩⟩
  refine ⟨TT F K (!c),Mk,Ps,y,f,s,X.TT_sub _,Subset.trans (filter_subset _ _) (PP_sub c),
    Subset.trans (filter_subset _ _) (PP_sub c),t2,rfl,rfl,yT,mxT,yst,noT,passT,by omega,?_,fMk,?_,?_,
    ?_,sPs,?_,?_,(markRule_of_sides X R (ne (!c)) t2 r2 q11).mono (union_subset (filter_subset _ _) (filter_subset _ _))⟩
  · intro i hi
    obtain ⟨hp,lt⟩ := mem_filter.mp hi
    have := X.mark_end (X.TT_sub (!c)) t2 yT mxT yst (fun j h => by simpa using noT j h)
      (PP_sub c hp) (notT i hp) lt
    exact ⟨lt,by simpa using this,(mem_PP.mp hp).2.2⟩
  · intro i hi
    exact first i (PP_sub c (mem_filter.mp hi).1) c (mem_PP.mp (mem_filter.mp hi).1).2.1
  · intro i hi e
    exact lt_of_le_of_ne (first i (X.TT_sub _ hi) (!c) e) fun h => notT f fP (h ▸ hi)
  · intro i hi
    obtain ⟨hp,lt⟩ := mem_filter.mp hi
    exact ⟨lt,fun u hu => X.post_end (X.TT_sub _) t2 mxT noT (PP_sub c hp) lt (mem_PP.mp hp).2.2 hu,
      (mem_PP.mp hp).2.2⟩
  · intro i hi
    exact last i (PP_sub c (mem_filter.mp hi).1) c (mem_PP.mp (mem_filter.mp hi).1).2.2
  · refine card_le_card fun i hi => ?_
    obtain ⟨hp,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,lt.trans_le (X.zz_le_yy (!c) (ne (!c)))⟩,
      fun j hj e => lt.trans_le (X.zz_le_PP (!c) (ne (!c)) (X.TT_pass (!c) hj e))⟩

/-- **El caso F.** Con |TT c| = |RR c| = 22, |TT !c| = |RR !c| = 23 y sin puntos de W entre `f` y
`s`, |P_!c| = |P_c| + 1. Hay una configuración del caso F a cada lado (la de la derecha es la del
conjunto reflejado). Los puntos posteriores de cada lado son las primeras marcas del otro, así que en
uno de los dos lados hay al menos tantas marcas anteriores a todos los altos como posteriores. -/
theorem caseF (R : Refs45) (sz : K.card = 45) {s f : ℝ} {c : Bool}
    (hs : s ∈ K) (st : F.Starts c K 5 s) (last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ s)
    (hf : f ∈ K) (en : F.Ends c K 5 f) (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i)
    (t1 : (TT F K c).card = 22) (t2 : (TT F K (!c)).card = 23)
    (r1 : (RR F K c).card = 22) (r2 : (RR F K (!c)).card = 23)
    (dw : ((WW F K).filter fun i => zz F K c ≤ i ∧ i ≤ yy F K c).card = 0) : False := by
  have ne := X.pne (by omega)
  obtain ⟨ys,_,_⟩ := X.s_facts sz hs st last t2
  obtain ⟨zf,_,_⟩ := X.f_facts sz hf en first r2
  -- el recuento: q = p + 1
  have uc := X.u_count c (ne c) ys
  have vc := X.v_count c (ne c) zf
  have sp := X.split_W c (ne c)
  simp only [ys,zf] at sp dw
  have cnt := X.count_c c
  have pq : (PP F K (!c)).card = (PP F K c).card + 1 := by omega
  have pass := R.pass _ F K X c
  have p10 : (PP F K c).card ≤ 10 := by omega
  -- las dos configuraciones
  obtain ⟨hL,sL,aL,bL⟩ := X.caseF_cfg R sz hs st last hf en first t2 r2 pq (by omega)
  obtain ⟨hR,sR,aR,bR⟩ := X.reverse.caseF_cfg R (s := -f) (f := -s)
    (by rw [card_image_of_injective _ neg_injective,sz]) (mem_image_of_mem _ hf)
    (reverse_starts.mpr (by simpa using en)) (X.last_rev first) (mem_image_of_mem _ hs)
    (reverse_ends.mpr (by simpa using st)) (X.first_rev last)
    (by rw [card_TT_rev,r2]) (by rw [card_RR_rev,t2]) (by rw [card_PP_rev,card_PP_rev,pq])
    (by rw [card_PP_rev]; omega)
  have ea : ((PP F.reverse (K.image Neg.neg) c).filter (· < yy F.reverse (K.image Neg.neg) (!c))).card =
      ((PP F K c).filter (zz F K (!c) < ·)).card := by
    rw [PP_rev,yy_rev,card_filter_neg_lt]
  have eb : ((PP F.reverse (K.image Neg.neg) c).filter (yy F.reverse (K.image Neg.neg) (!c) < ·)).card =
      ((PP F K c).filter (· < zz F K (!c))).card := by
    rw [PP_rev,yy_rev,card_filter_neg_gt]
  have ek : ((PP F.reverse (K.image Neg.neg) c).filter (· < zz F.reverse (K.image Neg.neg) (!c))).card =
      ((PP F K c).filter (yy F K (!c) < ·)).card := by
    rw [PP_rev,zz_rev,card_filter_neg_lt]
  rw [card_PP_rev] at sR
  by_cases L6 : ((PP F K c).filter (· < yy F K (!c))).card ≤ 6
  · by_cases R6 : ((PP F K c).filter (zz F K (!c) < ·)).card ≤ 6
    · by_cases hb : ((PP F K c).filter (yy F K (!c) < ·)).card ≤
          ((PP F K c).filter (· < zz F K (!c))).card
      · exact R.caseF _ F K X c _ _ _ aL L6 bL hb (by omega) hL
      exact R.caseF _ _ _ X.reverse c _ _ _ aR (by rw [ea]; exact R6) bR
        (by rw [eb,ek]; omega) (by omega) hR
    exact R.marks _ _ _ X.reverse (!c) _ _ (by omega) (by omega) (.inl (by omega)) hR.marks
  exact R.marks _ F K X (!c) _ _ (by omega) (by omega) (.inl (by omega)) hL.marks

/-- **Ningún conjunto con el contexto tiene 45 puntos**, dadas las refutaciones. -/
theorem no45 (R : Refs45) (sz : K.card = 45) : False := by
  have ne := X.pne (by omega)
  -- s: el último comienzo
  have stne : (K.filter fun i => ∃ d, F.Starts d K 5 i).Nonempty := by
    obtain ⟨g,hg⟩ := ne true
    exact ⟨g,mem_filter.mpr ⟨PP_sub _ hg,true,(mem_PP.mp hg).2.2⟩⟩
  obtain ⟨hs,c,st⟩ := mem_filter.mp (max'_mem _ stne)
  have last : ∀ i ∈ K, ∀ d, F.Starts d K 5 i → i ≤ (K.filter fun i => ∃ d, F.Starts d K 5 i).max' stne :=
    fun i hi d h => le_max' _ _ (mem_filter.mpr ⟨hi,d,h⟩)
  -- f: el primer final
  have enne : (K.filter fun i => ∃ d, F.Ends d K 5 i).Nonempty := by
    obtain ⟨g,hg⟩ := ne true
    exact ⟨g,mem_filter.mpr ⟨PP_sub _ hg,true,(mem_PP.mp hg).2.1⟩⟩
  obtain ⟨hf,e,en⟩ := mem_filter.mp (min'_mem _ enne)
  have first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → (K.filter fun i => ∃ d, F.Ends d K 5 i).min' enne ≤ i :=
    fun i hi d h => min'_le _ _ (mem_filter.mpr ⟨hi,d,h⟩)
  -- el recuento
  have df := X.deficit ne
  have A : ¬ ((TT F K c).card = 23 ∧ 22 ≤ (TT F K (!c)).card) := fun h =>
    X.lemmaA R sz hs st last h.1 h.2
  have B : ¬ ((RR F K e).card = 23 ∧ 22 ≤ (RR F K (!e)).card) := fun h =>
    X.lemmaA_right R sz hf en first h.1 h.2
  have t1 := X.TT_le true (ne true)
  have t2 := X.TT_le false (ne false)
  have r1 := X.RR_le true (ne true)
  have r2 := X.RR_le false (ne false)
  rw [sz] at df
  have key : (TT F K c).card = 22 ∧ (TT F K (!c)).card = 23 ∧ (RR F K e).card = 22 ∧
      (RR F K (!e)).card = 23 ∧ ∀ d, ((WW F K).filter fun i => zz F K d ≤ i ∧ i ≤ yy F K d).card = 0 := by
    cases c <;> cases e <;> simp only [Bool.not_true,Bool.not_false] at A B ⊢ <;>
      exact ⟨by omega,by omega,by omega,by omega,fun d => by cases d <;> omega⟩
  obtain ⟨k1,k2,k3,k4,dw⟩ := key
  have ec := X.ends_same sz hs st last hf en first k1 k2 k3 k4
  subst ec
  exact X.caseF R sz hs st last hf en first k1 k2 k3 k4 (dw _)

/-- **Un conjunto con el contexto tiene como mucho 44 puntos**, dadas las refutaciones. -/
theorem kept44 (R : Refs45) : K.card ≤ 44 := by
  by_contra! h
  obtain ⟨L,lk,lc⟩ := exists_subset_card_eq (show 45 ≤ K.card by omega)
  exact (X.mono lk).no45 R lc

end Ctx
end ES7.Frame

#print axioms ES7.Frame.Ctx.kept44

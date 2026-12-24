import ES7.Kept44

/-! # El contexto de 45 puntos visto al revés (camino a 69)

Al reflejar el eje (x ↦ -x, `Frame.reverse`), los puntos que terminan una cadena pasan a empezarla y
al revés; el color no cambia. El contexto `Ctx` pasa al conjunto reflejado, y el núcleo de la
izquierda del reflejado es el reflejo del de la derecha. Así el lema A da también su versión de la
derecha (`lemmaA_right`). El contexto pasa además a cualquier subconjunto (`Ctx.mono`). -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K T : Finset ℝ} {c : Bool} {n : ℕ} {x : ℝ}

theorem mem_image_neg {A : Finset ℝ} {i : ℝ} : i ∈ A.image Neg.neg ↔ -i ∈ A := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using hj
  intro h
  exact mem_image.mpr ⟨-i,h,neg_neg i⟩

theorem image_neg_neg (A : Finset ℝ) : (A.image Neg.neg).image Neg.neg = A := by
  ext i
  rw [mem_image_neg,mem_image_neg,neg_neg]

theorem chain_of_reverse {U : Finset ℝ} (h : F.reverse.chain c U) :
    F.chain c (U.image Neg.neg) := by
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact reverse_turn.mp (h z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab))

theorem reverse_has_iff : F.reverse.Has c (T.image Neg.neg) n ↔ F.Has c T n := by
  constructor
  · exact reverse_has
  rintro ⟨U,hu,sz,ch⟩
  exact ⟨U.image Neg.neg,image_mono _ hu,by rw [card_image_of_injective _ neg_injective,sz],
    reverse_chain ch⟩

theorem reverse_ends : F.reverse.Ends c (T.image Neg.neg) n x ↔ F.Starts c T n (-x) := by
  constructor
  · rintro ⟨U,hu,sz,ch,xu,mx⟩
    refine ⟨U.image Neg.neg,fun i hi => ?_,by rw [card_image_of_injective _ neg_injective,sz],
      chain_of_reverse ch,mem_image_of_mem _ xu,fun i hi => ?_⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_image_neg.mp (hu hj)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mx j hj)
  rintro ⟨U,hu,sz,ch,xu,mn⟩
  refine ⟨U.image Neg.neg,image_mono _ hu,by rw [card_image_of_injective _ neg_injective,sz],
    reverse_chain ch,mem_image_neg.mpr xu,fun i hi => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le.mp (mn j hj)

theorem reverse_starts : F.reverse.Starts c (T.image Neg.neg) n x ↔ F.Ends c T n (-x) := by
  constructor
  · rintro ⟨U,hu,sz,ch,xu,mn⟩
    refine ⟨U.image Neg.neg,fun i hi => ?_,by rw [card_image_of_injective _ neg_injective,sz],
      chain_of_reverse ch,mem_image_of_mem _ xu,fun i hi => ?_⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_image_neg.mp (hu hj)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mn j hj)
  rintro ⟨U,hu,sz,ch,xu,mx⟩
  refine ⟨U.image Neg.neg,image_mono _ hu,by rw [card_image_of_injective _ neg_injective,sz],
    reverse_chain ch,mem_image_neg.mpr xu,fun i hi => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact le_neg.mp (mx j hj)

/-- Un subconjunto del reflejo de K es el reflejo de un subconjunto de K. -/
theorem sub_image_neg {T : Finset ℝ} (h : T ⊆ K.image Neg.neg) :
    ∃ T₀ ⊆ K, T = T₀.image Neg.neg :=
  ⟨T.image Neg.neg,fun i hi => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_image_neg.mp (h hj),(image_neg_neg T).symm⟩

theorem last_neg {T₀ : Finset ℝ} {x : ℝ} :
    (∀ y ∈ T₀.image Neg.neg, y ≤ -x) ↔ ∀ y ∈ T₀, x ≤ y := by
  simp only [forall_mem_image,neg_le_neg_iff]

theorem first_neg {T₀ : Finset ℝ} {x : ℝ} :
    (∀ y ∈ T₀.image Neg.neg, -x ≤ y) ↔ ∀ y ∈ T₀, y ≤ x := by
  simp only [forall_mem_image,neg_le_neg_iff]

namespace Ctx

/-- El contexto pasa a los subconjuntos. -/
theorem mono (X : Ctx F K) {L : Finset ℝ} (sub : L ⊆ K) : Ctx F L where
  gp := X.gp
  avoid := X.avoid
  bal := ⟨Subset.trans sub X.bal.1,fun c h => X.bal.2 c (h.mono sub)⟩
  anyK := fun T tl c no x hx h => X.anyK T (Subset.trans tl sub) c no x hx
    (h.imp (fun h => ⟨h.1,h.2.imp fun _ s => s.mono sub⟩) (fun h => ⟨h.1,h.2.imp fun _ e => e.mono sub⟩))
  same := fun T tl c no x hx h => X.same T (Subset.trans tl sub) c no x hx
    (h.imp (fun h => ⟨h.1,h.2.mono sub⟩) (fun h => ⟨h.1,h.2.mono sub⟩))

/-- El contexto pasa al conjunto reflejado. -/
theorem reverse (X : Ctx F K) : Ctx F.reverse (K.image Neg.neg) where
  gp := X.gp.mirror
  avoid := mirror_avoid X.avoid
  bal := ⟨image_mono Neg.neg X.bal.1,fun e h => X.bal.2 e (reverse_has h)⟩
  anyK := by
    intro T tk c no x hx h
    obtain ⟨T₀,t0,rfl⟩ := sub_image_neg tk
    obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
    rw [card_image_of_injective _ neg_injective]
    refine X.anyK T₀ t0 c (fun h => no (reverse_has_iff.mpr h)) x₀ hx₀ ?_
    rcases h with ⟨mx,d,st⟩ | ⟨mn,d,en⟩
    · exact .inr ⟨last_neg.mp mx,d,by simpa using reverse_starts.mp st⟩
    exact .inl ⟨first_neg.mp mn,d,by simpa using reverse_ends.mp en⟩
  same := by
    intro T tk c no x hx h
    obtain ⟨T₀,t0,rfl⟩ := sub_image_neg tk
    obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
    rw [card_image_of_injective _ neg_injective]
    refine X.same T₀ t0 c (fun h => no (reverse_has_iff.mpr h)) x₀ hx₀ ?_
    rcases h with ⟨mx,st⟩ | ⟨mn,en⟩
    · exact .inr ⟨last_neg.mp mx,by simpa using reverse_starts.mp st⟩
    exact .inl ⟨first_neg.mp mn,by simpa using reverse_ends.mp en⟩

end Ctx

/-! ### Los conjuntos del reflejado -/

theorem mem_UU_rev {i : ℝ} : i ∈ UU F.reverse (K.image Neg.neg) ↔ -i ∈ VV F K := by
  rw [mem_UU,mem_VV,mem_image_neg]
  simp only [reverse_ends]

theorem mem_VV_rev {i : ℝ} : i ∈ VV F.reverse (K.image Neg.neg) ↔ -i ∈ UU F K := by
  rw [mem_VV,mem_UU,mem_image_neg]
  simp only [reverse_starts]

theorem mem_WW_rev {i : ℝ} : i ∈ WW F.reverse (K.image Neg.neg) ↔ -i ∈ WW F K := by
  rw [mem_WW,mem_WW,mem_image_neg]
  simp only [reverse_starts,reverse_ends]
  tauto

theorem mem_PP_rev {d : Bool} {i : ℝ} : i ∈ PP F.reverse (K.image Neg.neg) d ↔ -i ∈ PP F K d := by
  rw [mem_PP,mem_PP,mem_image_neg,reverse_ends,reverse_starts]
  tauto

theorem PP_rev (d : Bool) : PP F.reverse (K.image Neg.neg) d = (PP F K d).image Neg.neg := by
  ext i
  rw [mem_PP_rev,mem_image_neg]

theorem LS_rev (d : Bool) : LS F.reverse (K.image Neg.neg) d = (HS F K d).image Neg.neg := by
  ext i
  simp only [LS,HS,mem_sdiff,mem_union,mem_UU_rev,mem_PP_rev,mem_WW_rev,mem_image_neg]

theorem dmax_image_neg (A : Finset ℝ) :
    (if h : (A.image Neg.neg).Nonempty then (A.image Neg.neg).max' h else 0) =
      -(if h : A.Nonempty then A.min' h else 0) := by
  by_cases h : A.Nonempty
  · have h' : (A.image Neg.neg).Nonempty := h.image _
    rw [dif_pos h',dif_pos h]
    apply le_antisymm
    · exact max'_le _ _ _ fun y hy => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact neg_le_neg (min'_le _ _ hj)
    exact le_max' _ _ (mem_image_of_mem _ (min'_mem _ _))
  have h' : ¬ (A.image Neg.neg).Nonempty := fun e => h (image_nonempty.mp e)
  rw [dif_neg h',dif_neg h,neg_zero]

theorem yy_rev (d : Bool) : yy F.reverse (K.image Neg.neg) d = -zz F K d := by
  unfold yy zz
  simp only [LS_rev]
  exact dmax_image_neg _

theorem TT_rev (d : Bool) : TT F.reverse (K.image Neg.neg) d = (RR F K d).image Neg.neg := by
  ext i
  rw [mem_image_neg,mem_TT,mem_RR,mem_union,mem_union,mem_UU_rev,mem_PP_rev,yy_rev,le_neg]

theorem card_TT_rev (d : Bool) : (TT F.reverse (K.image Neg.neg) d).card = (RR F K d).card := by
  rw [TT_rev,card_image_of_injective _ neg_injective]

theorem HS_rev (d : Bool) : HS F.reverse (K.image Neg.neg) d = (LS F K d).image Neg.neg := by
  ext i
  simp only [LS,HS,mem_sdiff,mem_union,mem_VV_rev,mem_PP_rev,mem_WW_rev,mem_image_neg]

theorem dmin_image_neg (A : Finset ℝ) :
    (if h : (A.image Neg.neg).Nonempty then (A.image Neg.neg).min' h else 0) =
      -(if h : A.Nonempty then A.max' h else 0) := by
  by_cases h : A.Nonempty
  · have h' : (A.image Neg.neg).Nonempty := h.image _
    rw [dif_pos h',dif_pos h]
    apply le_antisymm
    · exact min'_le _ _ (mem_image_of_mem _ (max'_mem _ _))
    exact le_min' _ _ _ fun y hy => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact neg_le_neg (le_max' _ _ hj)
  have h' : ¬ (A.image Neg.neg).Nonempty := fun e => h (image_nonempty.mp e)
  rw [dif_neg h',dif_neg h,neg_zero]

theorem zz_rev (d : Bool) : zz F.reverse (K.image Neg.neg) d = -yy F K d := by
  unfold yy zz
  simp only [HS_rev]
  exact dmin_image_neg _

theorem RR_rev (d : Bool) : RR F.reverse (K.image Neg.neg) d = (TT F K d).image Neg.neg := by
  ext i
  rw [mem_image_neg,mem_RR,mem_TT,mem_union,mem_union,mem_VV_rev,mem_PP_rev,zz_rev,neg_le]

theorem card_RR_rev (d : Bool) : (RR F.reverse (K.image Neg.neg) d).card = (TT F K d).card := by
  rw [RR_rev,card_image_of_injective _ neg_injective]

theorem card_PP_rev (d : Bool) : (PP F.reverse (K.image Neg.neg) d).card = (PP F K d).card := by
  rw [PP_rev,card_image_of_injective _ neg_injective]

/-- Los puntos de `A` reflejados que van antes de `-z` son los reflejos de los que van después de `z`. -/
theorem card_filter_neg_lt (A : Finset ℝ) (z : ℝ) :
    ((A.image Neg.neg).filter (· < -z)).card = (A.filter (z < ·)).card := by
  rw [filter_image,card_image_of_injective _ neg_injective]
  simp only [neg_lt_neg_iff]

theorem card_filter_neg_gt (A : Finset ℝ) (z : ℝ) :
    ((A.image Neg.neg).filter (-z < ·)).card = (A.filter (· < z)).card := by
  rw [filter_image,card_image_of_injective _ neg_injective]
  simp only [neg_lt_neg_iff]

namespace Ctx
variable (X : Ctx F K)
include X

/-- **Lema A por la derecha.** Sea `f` el primer punto que termina una cadena, de color `e`. Si el
núcleo de la derecha de `e` tiene 23 puntos y el de `!e` al menos 22, falla una refutación. Es el
lema A del conjunto reflejado. -/
theorem lemmaA_right (R : Refs45) (sz : K.card = 45) {f : ℝ} {e : Bool} (hf : f ∈ K)
    (en : F.Ends e K 5 f) (first : ∀ i ∈ K, ∀ d, F.Ends d K 5 i → f ≤ i)
    (r23 : (RR F K e).card = 23) (r22 : 22 ≤ (RR F K (!e)).card) : False := by
  refine X.reverse.lemmaA R (by rw [card_image_of_injective _ neg_injective,sz]) (s := -f)
    (mem_image_of_mem _ hf) (reverse_starts.mpr (by simpa using en)) ?_
    (by rw [card_TT_rev,r23]) (by rw [card_TT_rev]; exact r22)
  intro i hi d st
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (first j hj d (by simpa using reverse_starts.mp st))

end Ctx
end ES7.Frame

import ES7.TerminalSame22
import ES7.Equality

/-! # Un conjunto equilibrado y sus núcleos terminales (camino a 69)

Para un conjunto equilibrado K:
- `UU`: puntos que no terminan ninguna cinco-cadena;
- `VV`: puntos que no empiezan ninguna;
- `WW` = U ∩ V;
- `PP d`: puntos que terminan y empiezan una de color d.

Para cada color d, `yy d` es el último punto de (U ∪ P d) \ W y `TT d` = (U ∪ P d) ∩ (≤ yy d).
Al revés, `zz d` es el primero de (V ∪ P d) \ W y `RR d` = (V ∪ P d) ∩ (≥ zz d).

Aquí:
- la cota terminal: 23, o 22 si el extremo es del mismo tipo (`Ctx.same`, de `terminal_same22`);
- la desigualdad 2|K| + Σ_d |W ∩ [zz d, yy d]| ≤ Σ_d (|TT d| + |RR d|).

Ver `../../k45/README.md`, hechos (H1) a (H4). -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

section Sets
variable (F K)
def UU : Finset ℝ := K.filter fun i => ∀ d, ¬ F.Ends d K 5 i
def VV : Finset ℝ := K.filter fun i => ∀ d, ¬ F.Starts d K 5 i
def WW : Finset ℝ := K.filter fun i => (∀ d, ¬ F.Ends d K 5 i) ∧ ∀ d, ¬ F.Starts d K 5 i
def PP (d : Bool) : Finset ℝ := K.filter fun i => F.Ends d K 5 i ∧ F.Starts d K 5 i
/-- Los puntos de U ∪ P d que empiezan alguna cadena. -/
def LS (d : Bool) : Finset ℝ := (UU F K ∪ PP F K d) \ WW F K
/-- Los puntos de V ∪ P d que terminan alguna cadena. -/
def HS (d : Bool) : Finset ℝ := (VV F K ∪ PP F K d) \ WW F K
def yy (d : Bool) : ℝ := if h : (LS F K d).Nonempty then (LS F K d).max' h else 0
def zz (d : Bool) : ℝ := if h : (HS F K d).Nonempty then (HS F K d).min' h else 0
def TT (d : Bool) : Finset ℝ := (UU F K ∪ PP F K d).filter (· ≤ yy F K d)
def RR (d : Bool) : Finset ℝ := (VV F K ∪ PP F K d).filter (zz F K d ≤ ·)
end Sets

theorem mem_UU {i : ℝ} : i ∈ UU F K ↔ i ∈ K ∧ ∀ d, ¬ F.Ends d K 5 i := mem_filter
theorem mem_VV {i : ℝ} : i ∈ VV F K ↔ i ∈ K ∧ ∀ d, ¬ F.Starts d K 5 i := mem_filter
theorem mem_WW {i : ℝ} : i ∈ WW F K ↔ i ∈ K ∧ (∀ d, ¬ F.Ends d K 5 i) ∧ ∀ d, ¬ F.Starts d K 5 i :=
  mem_filter
theorem mem_PP {d : Bool} {i : ℝ} : i ∈ PP F K d ↔ i ∈ K ∧ F.Ends d K 5 i ∧ F.Starts d K 5 i :=
  mem_filter

theorem UU_sub : UU F K ⊆ K := filter_subset _ _
theorem VV_sub : VV F K ⊆ K := filter_subset _ _
theorem WW_sub : WW F K ⊆ K := filter_subset _ _
theorem PP_sub (d : Bool) : PP F K d ⊆ K := filter_subset _ _
theorem WW_eq : WW F K = UU F K ∩ VV F K := by
  ext i; rw [mem_inter,mem_UU,mem_VV,mem_WW]; tauto
theorem WW_UU : WW F K ⊆ UU F K := fun i h => (mem_inter.mp (WW_eq ▸ h)).1
theorem WW_VV : WW F K ⊆ VV F K := fun i h => (mem_inter.mp (WW_eq ▸ h)).2

theorem mem_TT {d : Bool} {i : ℝ} : i ∈ TT F K d ↔ (i ∈ UU F K ∪ PP F K d) ∧ i ≤ yy F K d :=
  mem_filter
theorem mem_RR {d : Bool} {i : ℝ} : i ∈ RR F K d ↔ (i ∈ VV F K ∪ PP F K d) ∧ zz F K d ≤ i :=
  mem_filter

/-- Lo que se usa del conjunto equilibrado: posición general, sin heptágono, la cota terminal
para los dos tipos (`terminal_any`) y la del mismo tipo con 22 (`terminal_same22`). -/
structure Ctx (F : Frame S) (K : Finset ℝ) : Prop where
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  bal : F.Balanced K
  anyK : ∀ T ⊆ K, ∀ c : Bool, ¬ F.Has c T 5 → ∀ x ∈ T,
    ((∀ y ∈ T, y ≤ x) ∧ ∃ d, F.Starts d K 5 x) ∨ ((∀ y ∈ T, x ≤ y) ∧ ∃ d, F.Ends d K 5 x) → T.card ≤ 23
  same : ∀ T ⊆ K, ∀ c : Bool, ¬ F.Has c T 5 → ∀ x ∈ T,
    ((∀ y ∈ T, y ≤ x) ∧ F.Starts c K 5 x) ∨ ((∀ y ∈ T, x ≤ y) ∧ F.Ends c K 5 x) → T.card ≤ 22

namespace Ctx
variable (X : Ctx F K)
include X

theorem clash {d : Bool} {i : ℝ} (e : F.Ends d K 5 i) (s : F.Starts (!d) K 5 i) : False :=
  X.bal.disjoint X.gp (c := !d) (by simpa using e) s

theorem PP_UU (d : Bool) : Disjoint (UU F K) (PP F K d) :=
  disjoint_left.mpr fun _ h h' => (mem_UU.mp h).2 d (mem_PP.mp h').2.1
theorem PP_VV (d : Bool) : Disjoint (VV F K) (PP F K d) :=
  disjoint_left.mpr fun _ h h' => (mem_VV.mp h).2 d (mem_PP.mp h').2.2
theorem PP_PP : Disjoint (PP F K true) (PP F K false) :=
  disjoint_left.mpr fun i h h' => X.clash (mem_PP.mp h).2.1 (by simpa using (mem_PP.mp h').2.2)
theorem PP_WW (d : Bool) {i : ℝ} (h : i ∈ PP F K d) : i ∉ WW F K :=
  fun h' => (mem_WW.mp h').2.1 d (mem_PP.mp h).2.1

/-- Un punto que termina y empieza cadenas está en P de su color. -/
theorem endStart {d e : Bool} {i : ℝ} (hi : i ∈ K) (en : F.Ends d K 5 i) (st : F.Starts e K 5 i) :
    i ∈ PP F K d := by
  have : e = d := by
    by_contra ne
    exact X.clash en (by rwa [show (!d) = e from (Bool.eq_not.mpr ne).symm])
  subst this
  exact mem_PP.mpr ⟨hi,en,st⟩

theorem cover {i : ℝ} (hi : i ∈ K) :
    i ∈ UU F K ∨ i ∈ VV F K ∨ i ∈ PP F K true ∨ i ∈ PP F K false := by
  by_cases hu : ∀ d, ¬ F.Ends d K 5 i
  · exact .inl (mem_UU.mpr ⟨hi,hu⟩)
  by_cases hv : ∀ d, ¬ F.Starts d K 5 i
  · exact .inr (.inl (mem_VV.mpr ⟨hi,hv⟩))
  obtain ⟨d,hd⟩ := not_forall_not.mp hu
  obtain ⟨e,he⟩ := not_forall_not.mp hv
  have := X.endStart hi hd he
  cases d
  · exact .inr (.inr (.inr this))
  · exact .inr (.inr (.inl this))

theorem count : (UU F K).card + (VV F K).card + (PP F K true).card + (PP F K false).card =
    K.card + (WW F K).card := by
  have h1 := card_union_add_card_inter (UU F K) (VV F K)
  rw [← WW_eq] at h1
  have h2 : Disjoint (UU F K ∪ VV F K) (PP F K true ∪ PP F K false) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨X.PP_UU true,X.PP_UU false⟩,
      disjoint_union_right.mpr ⟨X.PP_VV true,X.PP_VV false⟩⟩
  have h3 : (UU F K ∪ VV F K) ∪ (PP F K true ∪ PP F K false) = K := by
    ext i
    constructor
    · intro h
      rcases mem_union.mp h with h | h <;> rcases mem_union.mp h with h | h
      · exact UU_sub h
      · exact VV_sub h
      · exact PP_sub _ h
      · exact PP_sub _ h
    intro hi
    rcases X.cover hi with h | h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_union_right _ h)
  have h4 := congrArg card h3
  rw [card_union_of_disjoint h2,card_union_of_disjoint X.PP_PP] at h4
  omega

theorem uu20 : (UU F K).card ≤ 20 := by
  have no : ∀ c, ¬ F.Has c (UU F K) 5 := fun c h => by
    obtain ⟨i,hi,e⟩ := h.ends (by decide)
    exact (mem_UU.mp hi).2 _ (e.mono UU_sub)
  exact cup_cap (c := true) X.gp (Subset.trans UU_sub X.bal.1) 3 3 (no _) (no _)

theorem vv20 : (VV F K).card ≤ 20 := by
  have no : ∀ c, ¬ F.Has c (VV F K) 5 := fun c h => by
    obtain ⟨i,hi,e⟩ := h.starts (by decide)
    exact (mem_VV.mp hi).2 _ (e.mono VV_sub)
  exact cup_cap (c := true) X.gp (Subset.trans VV_sub X.bal.1) 3 3 (no _) (no _)

/-! ### El núcleo terminal de la izquierda -/

theorem LS_starts {d : Bool} {i : ℝ} (h : i ∈ LS F K d) : ∃ e, F.Starts e K 5 i := by
  obtain ⟨h,w⟩ := mem_sdiff.mp h
  rcases mem_union.mp h with h | h
  · by_contra! no
    exact w (mem_WW.mpr ⟨UU_sub h,(mem_UU.mp h).2,no⟩)
  exact ⟨d,(mem_PP.mp h).2.2⟩

theorem LS_ne (d : Bool) (ne : (PP F K d).Nonempty) : (LS F K d).Nonempty := by
  obtain ⟨i,hi⟩ := ne
  exact ⟨i,mem_sdiff.mpr ⟨mem_union_right _ hi,X.PP_WW d hi⟩⟩

theorem yy_mem (d : Bool) (ne : (PP F K d).Nonempty) : yy F K d ∈ LS F K d := by
  unfold yy; rw [dif_pos (X.LS_ne d ne)]; exact max'_mem _ _

theorem le_yy (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ LS F K d) : i ≤ yy F K d := by
  unfold yy; rw [dif_pos (X.LS_ne d ne)]; exact le_max' _ _ h

theorem PP_le_yy (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ PP F K d) : i ≤ yy F K d :=
  X.le_yy d ne (mem_sdiff.mpr ⟨mem_union_right _ h,X.PP_WW d h⟩)

/-- Lo que hay en U ∪ P d después de yy d es de W. -/
theorem after_yy (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ UU F K ∪ PP F K d)
    (lt : yy F K d < i) : i ∈ WW F K := by
  by_contra w
  exact lt.not_ge (X.le_yy d ne (mem_sdiff.mpr ⟨h,w⟩))

theorem TT_sub (d : Bool) : TT F K d ⊆ K := fun i h => by
  rcases mem_union.mp (mem_filter.mp h).1 with h | h
  · exact UU_sub h
  · exact PP_sub _ h

theorem yy_TT (d : Bool) (ne : (PP F K d).Nonempty) : yy F K d ∈ TT F K d :=
  mem_TT.mpr ⟨(mem_sdiff.mp (X.yy_mem d ne)).1,le_rfl⟩

theorem TT_no (d : Bool) : ¬ F.Has (!d) (TT F K d) 5 := by
  intro h
  obtain ⟨i,hi,e⟩ := h.ends (by decide)
  rcases mem_union.mp (mem_TT.mp hi).1 with u | p
  · exact (mem_UU.mp u).2 _ (e.mono (X.TT_sub d))
  exact X.clash (e.mono (X.TT_sub d)) (by simpa using (mem_PP.mp p).2.2)

theorem TT_le (d : Bool) (ne : (PP F K d).Nonempty) : (TT F K d).card ≤ 23 := by
  obtain ⟨e,st⟩ := X.LS_starts (X.yy_mem d ne)
  exact X.anyK _ (X.TT_sub d) (!d) (X.TT_no d) _ (X.yy_TT d ne)
    (.inl ⟨fun i h => (mem_TT.mp h).2,e,st⟩)

/-- Cota del mismo tipo: si el último punto empieza una cadena de color !d, son como mucho 22. -/
theorem TT_same (d : Bool) (ne : (PP F K d).Nonempty) (st : F.Starts (!d) K 5 (yy F K d)) :
    (TT F K d).card ≤ 22 :=
  X.same _ (X.TT_sub d) (!d) (X.TT_no d) _ (X.yy_TT d ne) (.inl ⟨fun i h => (mem_TT.mp h).2,st⟩)

theorem cover_low (d : Bool) (ne : (PP F K d).Nonempty) :
    (UU F K ∪ PP F K d).card ≤ (TT F K d).card + ((WW F K).filter (yy F K d < ·)).card := by
  refine (card_le_card fun i h => ?_).trans (card_union_le _ _)
  by_cases le : i ≤ yy F K d
  · exact mem_union_left _ (mem_TT.mpr ⟨h,le⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨X.after_yy d ne h (not_le.mp le),not_le.mp le⟩)

/-! ### El núcleo terminal de la derecha -/

theorem HS_ends {d : Bool} {i : ℝ} (h : i ∈ HS F K d) : ∃ e, F.Ends e K 5 i := by
  obtain ⟨h,w⟩ := mem_sdiff.mp h
  rcases mem_union.mp h with h | h
  · by_contra! no
    exact w (mem_WW.mpr ⟨VV_sub h,no,(mem_VV.mp h).2⟩)
  exact ⟨d,(mem_PP.mp h).2.1⟩

theorem HS_ne (d : Bool) (ne : (PP F K d).Nonempty) : (HS F K d).Nonempty := by
  obtain ⟨i,hi⟩ := ne
  exact ⟨i,mem_sdiff.mpr ⟨mem_union_right _ hi,X.PP_WW d hi⟩⟩

theorem zz_mem (d : Bool) (ne : (PP F K d).Nonempty) : zz F K d ∈ HS F K d := by
  unfold zz; rw [dif_pos (X.HS_ne d ne)]; exact min'_mem _ _

theorem zz_le (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ HS F K d) : zz F K d ≤ i := by
  unfold zz; rw [dif_pos (X.HS_ne d ne)]; exact min'_le _ _ h

theorem zz_le_PP (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ PP F K d) : zz F K d ≤ i :=
  X.zz_le d ne (mem_sdiff.mpr ⟨mem_union_right _ h,X.PP_WW d h⟩)

theorem zz_le_yy (d : Bool) (ne : (PP F K d).Nonempty) : zz F K d ≤ yy F K d := by
  obtain ⟨i,hi⟩ := ne
  exact (X.zz_le_PP d ⟨i,hi⟩ hi).trans (X.PP_le_yy d ⟨i,hi⟩ hi)

/-- Lo que hay en V ∪ P d antes de zz d es de W. -/
theorem before_zz (d : Bool) (ne : (PP F K d).Nonempty) {i : ℝ} (h : i ∈ VV F K ∪ PP F K d)
    (lt : i < zz F K d) : i ∈ WW F K := by
  by_contra w
  exact lt.not_ge (X.zz_le d ne (mem_sdiff.mpr ⟨h,w⟩))

theorem RR_sub (d : Bool) : RR F K d ⊆ K := fun i h => by
  rcases mem_union.mp (mem_filter.mp h).1 with h | h
  · exact VV_sub h
  · exact PP_sub _ h

theorem zz_RR (d : Bool) (ne : (PP F K d).Nonempty) : zz F K d ∈ RR F K d :=
  mem_RR.mpr ⟨(mem_sdiff.mp (X.zz_mem d ne)).1,le_rfl⟩

theorem RR_no (d : Bool) : ¬ F.Has (!d) (RR F K d) 5 := by
  intro h
  obtain ⟨i,hi,e⟩ := h.starts (by decide)
  rcases mem_union.mp (mem_RR.mp hi).1 with v | p
  · exact (mem_VV.mp v).2 _ (e.mono (X.RR_sub d))
  exact X.clash (mem_PP.mp p).2.1 (e.mono (X.RR_sub d))

theorem RR_le (d : Bool) (ne : (PP F K d).Nonempty) : (RR F K d).card ≤ 23 := by
  obtain ⟨e,en⟩ := X.HS_ends (X.zz_mem d ne)
  exact X.anyK _ (X.RR_sub d) (!d) (X.RR_no d) _ (X.zz_RR d ne)
    (.inr ⟨fun i h => (mem_RR.mp h).2,e,en⟩)

/-- Cota del mismo tipo al revés: si el primer punto termina una cadena de color !d, son como
mucho 22. -/
theorem RR_same (d : Bool) (ne : (PP F K d).Nonempty) (en : F.Ends (!d) K 5 (zz F K d)) :
    (RR F K d).card ≤ 22 :=
  X.same _ (X.RR_sub d) (!d) (X.RR_no d) _ (X.zz_RR d ne) (.inr ⟨fun i h => (mem_RR.mp h).2,en⟩)

theorem cover_high (d : Bool) (ne : (PP F K d).Nonempty) :
    (VV F K ∪ PP F K d).card ≤ (RR F K d).card + ((WW F K).filter (· < zz F K d)).card := by
  refine (card_le_card fun i h => ?_).trans (card_union_le _ _)
  by_cases le : zz F K d ≤ i
  · exact mem_union_left _ (mem_RR.mpr ⟨h,le⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨X.before_zz d ne h (not_le.mp le),not_le.mp le⟩)

/-! ### El recuento -/

/-- W se reparte en lo que va antes de zz d, lo que va después de yy d y lo de en medio. -/
theorem split_W (d : Bool) (ne : (PP F K d).Nonempty) :
    ((WW F K).filter (yy F K d < ·)).card + ((WW F K).filter (· < zz F K d)).card +
      ((WW F K).filter fun i => zz F K d ≤ i ∧ i ≤ yy F K d).card = (WW F K).card := by
  have zy := X.zz_le_yy d ne
  rw [← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union,mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    intro h
    by_cases a : yy F K d < i
    · exact .inl (.inl ⟨h,a⟩)
    by_cases b : i < zz F K d
    · exact .inl (.inr ⟨h,b⟩)
    exact .inr ⟨h,not_lt.mp b,not_lt.mp a⟩
  · refine disjoint_left.mpr fun i h h' => ?_
    simp only [mem_union,mem_filter] at h h'
    rcases h with h | h
    · exact h.2.not_ge h'.2.2
    · exact h.2.not_ge h'.2.1
  · exact disjoint_left.mpr fun i h h' =>
      ((mem_filter.mp h).2.trans_le ((mem_filter.mp h').2.le.trans zy)).false |>.elim
      |> fun x => x

/-- Si a un color le faltan puntos de paso, el conjunto tiene como mucho 43 puntos. -/
theorem pne (big : 44 ≤ K.card) (d : Bool) : (PP F K d).Nonempty := by
  by_contra h
  have h0 : (PP F K d).card = 0 := by rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  have c := X.count
  have u := X.uu20
  have v := X.vv20
  have wu : (WW F K).card ≤ (UU F K).card := card_le_card WW_UU
  by_cases ne : (PP F K (!d)).Nonempty
  · have cl := X.cover_low (!d) ne
    have tl := X.TT_le (!d) ne
    have wl : ((WW F K).filter (yy F K (!d) < ·)).card ≤ (WW F K).card := card_le_card (filter_subset _ _)
    rw [card_union_of_disjoint (X.PP_UU _)] at cl
    cases d <;> simp only [Bool.not_false,Bool.not_true] at cl tl wl <;> omega
  have h1 : (PP F K (!d)).card = 0 := by rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  cases d <;> simp only [Bool.not_false,Bool.not_true] at h1 <;> omega

/-- **El recuento.** 2|K| + Σ_d |W ∩ [zz d, yy d]| ≤ Σ_d (|TT d| + |RR d|). -/
theorem deficit (ne : ∀ d, (PP F K d).Nonempty) :
    2 * K.card + ((WW F K).filter fun i => zz F K true ≤ i ∧ i ≤ yy F K true).card +
      ((WW F K).filter fun i => zz F K false ≤ i ∧ i ≤ yy F K false).card ≤
    (TT F K true).card + (TT F K false).card + (RR F K true).card + (RR F K false).card := by
  have c := X.count
  have l1 := X.cover_low true (ne true); have l2 := X.cover_low false (ne false)
  have h1 := X.cover_high true (ne true); have h2 := X.cover_high false (ne false)
  have s1 := X.split_W true (ne true); have s2 := X.split_W false (ne false)
  rw [card_union_of_disjoint (X.PP_UU _)] at l1 l2
  rw [card_union_of_disjoint (X.PP_VV _)] at h1 h2
  omega

end Ctx
end ES7.Frame

#print axioms ES7.Frame.Ctx.deficit
#print axioms ES7.Frame.Ctx.pne

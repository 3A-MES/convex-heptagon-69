import ES7.TerminalSame

/-! # Cota terminal del mismo tipo: 22 puntos (camino a 69)

`same_last` (`../../leanK/ES7/TerminalSame.lean`) con 23 puntos en lugar de 24: un conjunto sin
cinco-cadenas de color `c` cuyo último punto empieza una de color `c` tiene como mucho 22 puntos.
Usa las fórmulas S con 23 puntos y 3 a 11 altos (al menos tres, porque los bajos son como mucho
20) y la fórmula Y12. Es la cota (H4) de `../../k45/README.md`. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K W : Finset ℝ} {c : Bool} {a : ℝ}

/-- Las fórmulas de la cota del mismo tipo con 23 puntos. -/
structure Same23Unsat : Prop where
  s : ∀ h, 3 ≤ h → h ≤ 11 → Sym.Unsat (GenM.blocks ⟨.S,23,h⟩)
  y : Sym.Unsat (GenA.blocks ⟨false,12⟩)

/-- Veintitrés puntos sin cinco-cadenas de color `c`: el último no empieza ninguna. -/
theorem same_last23 (u : Same23Unsat) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (bal : F.Balanced K) (wk : W ⊆ K) (sz : W.card = 23) (no : ¬ F.Has c W 5)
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

/-- **Cota terminal del mismo tipo.** Un conjunto sin cinco-cadenas de color `c` cuyo último punto
empieza una de color `c`, o cuyo primer punto termina una de color `c`, tiene como mucho 22 puntos. -/
theorem terminal_same22 (u : Same23Unsat) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (bal : F.Balanced K) {T : Finset ℝ} (sub : T ⊆ K) (no : ¬ F.Has c T 5) {x : ℝ} (hx : x ∈ T)
    (h : ((∀ y ∈ T, y ≤ x) ∧ F.Starts c K 5 x) ∨ ((∀ y ∈ T, x ≤ y) ∧ F.Ends c K 5 x)) :
    T.card ≤ 22 := by
  by_contra! big
  obtain ⟨W,xw,wt,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; decide : ({x} : Finset ℝ).card ≤ 23) big
  have wx := singleton_subset_iff.mp xw
  have wk := Subset.trans wt sub
  have noW : ¬ F.Has c W 5 := fun h => no (h.mono wt)
  rcases h with ⟨mx,st⟩ | ⟨mn,en⟩
  · exact same_last23 u gp avoid bal wk sz noW wx (fun i hi => mx i (wt hi)) st
  obtain ⟨U,hu,ul,ch,xu,mm⟩ := en
  refine same_last23 u (S := S.image mirror) (F := F.reverse) (K := K.image Neg.neg)
    (W := W.image Neg.neg) (c := c) (a := -x) gp.mirror (mirror_avoid avoid)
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

end ES7

#print axioms ES7.terminal_same22

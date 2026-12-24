import GenR
import ES7.SelFMake
import ES7.Regla

/-! # La regla de alternancia en las selecciones

`Build.realiseR`: si los puntos exteriores cumplen `MarkRule`, la selección cumple la fórmula de
`../../genF/GenR.lean`, que añade a la de `GenF` las cláusulas de la regla. -/
noncomputable section
open scoped Classical
namespace ES7
open Finset Frame GenF Sym

/-- La regla, para los nombres de la fórmula. El 20 es el primer alto. -/
def SelF.Alterna {p : Par} (D : SelF p) : Prop :=
  ∀ i j k l, i ∈ mark p ++ posL p → j ∈ mark p ++ posL p → k ∈ mark p ++ posL p → l ∈ mark p ++ posL p →
    i < j → j < k → k < l → (l < vk0 p ∨ D.pt 20 < D.pt i) → D.T i j k ∨ D.T j k l

namespace SelFGood
variable {p : Par} (D : SelF p)

theorem reglaBlock (h1 : 0 < p.h) (A : D.Alterna) : Good (val D) (GenR.extra p) := by
  have sz := D.sizes
  unfold GenR.extra
  rw [Good.flat]
  intro g hg
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [i,j,k,l], _ =>
    have s := mpPair.sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
    have mi := sub.subset (by simp : i ∈ [i,j,k,l])
    have a := A i j k l mi (sub.subset (by simp)) (sub.subset (by simp)) (sub.subset (by simp))
      s.1.1 s.2.1.1 s.2.2.1
    show Good (val D) (GenR.quad p i j k l)
    unfold GenR.quad
    split
    next hl =>
      simp only [addG,hCons,hNil,or_false,rTurn D]
      exact a (.inl hl)
    next hl =>
      have bi := mpList mi
      have a20 : D.active 20 := .inr (.inl ⟨le_rfl,by omega⟩)
      simp only [addG,hCons,hNil,or_false,rNeg,rTurn D,rOrd D a20 (mpAct D bi) (by omega : 20 ≠ i)]
      by_cases q : D.pt 20 < D.pt i
      · exact (a (.inr q)).elim .inl fun v => .inr (.inl v)
      exact .inr (.inr q)

end SelFGood

open SelFGood in
theorem SelF.realiseR {p : Par} (D : SelF p) (h1 : 0 < p.h) (A : D.Alterna) :
    Sym.Input (GenR.blocks p) (val D) := by
  intro c hc
  obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hb with h | h
  · exact D.realise_val c (List.mem_flatMap.mpr ⟨b,h,hc⟩)
  refine Input.of_blocks _ (bs := [fun _ => GenR.extra p]) (fun b hb => ?_) c (List.mem_flatMap.mpr ⟨b,h,hc⟩)
  rw [List.mem_singleton.mp hb]
  exact reglaBlock D h1 A

variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

open SelFGood in
/-- **Toda configuración construida con `Build` que cumple la regla satisface la fórmula con la regla.** -/
theorem Build.realiseR {c : Bool} {C M P Ty T2 : Finset ℝ} {a : ℝ} {mz pr : Bool} {an : ℕ}
    (X : Build F K c C M ∅ P Ty T2 a mz pr an) (rule : MarkRule F K c C (M ∪ P) a) (lib : Bool) :
    ∃ v, Sym.Input (GenR.blocks ⟨(Build.highs F c C M ∅).card,M.card,0,P.card,T2.card,mz,pr,lib,23,4,false,an⟩) v := by
  obtain ⟨D,mr,dhi,dps,tr⟩ := X.selData lib
  have h3 := X.highs_ge
  refine ⟨_,D.realiseR (show 0 < (Build.highs F c C M ∅).card by omega) ?_⟩
  intro i j k l hi hj hk hl ij jk kl gate
  have sz := D.sizes
  simp only at sz
  have pt : ∀ x, x ∈ mark _ ++ posL _ → D.pt x ∈ M ∪ P := fun x hx => by
    rcases mpList hx with h | h
    · rw [D.ptMark h.1 h.2,mr]
      exact mem_union_left _ (listed_mem (by omega))
    rw [D.ptPos h.1 h.2,dps]
    exact mem_union_right _ (listed_mem (by omega))
  have lij := mpLt D (mpList hi) (mpList hj) ij
  have ljk := mpLt D (mpList hj) (mpList hk) jk
  have lkl := mpLt D (mpList hk) (mpList hl) kl
  show D.tri (D.pt i) (D.pt j) (D.pt k) ∨ D.tri (D.pt j) (D.pt k) (D.pt l)
  rw [D.tri_eq lij ljk,D.tri_eq ljk lkl,tr,tr]
  refine rule _ (pt i hi) _ (pt j hj) _ (pt k hk) _ (pt l hl) lij ljk lkl ?_
  rcases gate with g | g
  · left
    rcases mpList hl with h | h
    · rw [D.ptMark h.1 h.2,mr]
      exact (X.mh _ (listed_mem (by omega))).1
    omega
  right
  intro all
  have e : D.pt 20 = D.hi 0 := D.ptHigh (i := 20) le_rfl (by omega)
  have mem : D.hi 0 ∈ Build.highs F c C M ∅ := by rw [dhi]; exact listed_mem (by omega)
  have end0 : F.Ends c K 5 (D.hi 0) :=
    (mem_filter.mp mem).2.mono (union_subset (union_subset X.ck X.mkK) (empty_subset _))
  exact lt_asymm (e ▸ g) (all _ (mem_filter.mp mem).1 end0)

end ES7
#print axioms ES7.Build.realiseR

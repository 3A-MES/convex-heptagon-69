import ES7.Kept45
import ES7.AllG

/-! # ES(7) ≤ 70, a partir de las fórmulas

Como `seven_of_symbolic_all` (`../leanG/ES7/AllG.lean`), con `kept45` en lugar de la cota 46 de los
retenidos: una raíz, como mucho 45 retenidos y como mucho 23 rechazados. Todas las fórmulas son
hipótesis explícitas: las 151 de G, T24 (a través de `terminal`) y las de `KeptUnsat`. -/
namespace ES7
open Finset Frame

theorem seven_of_symbolic_70
    (terminal : ∀ {S : Finset Point} (F : Frame S),
      GeneralPosition S → ¬ HasHeptagon S → F.Terminal)
    (u : ∀ k h, AdmissibleG k h → GenG.Unsat k h) (uK : KeptUnsat)
    (S : Finset (ℝ × ℝ)) (size : 70 ≤ S.card) (gp : GeneralPosition S) : HasHeptagon S := by
  by_contra no
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  obtain ⟨K,R,w,hkr⟩ := greedy F no F.Q Subset.rfl
  have term := terminal F gp no
  have kept := kept45 uK gp no term w.bal
  have rejected := w.atMost23_symbolic gp no term u
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

end ES7

#print axioms ES7.seven_of_symbolic_70

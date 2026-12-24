import ES7.GRealise
import ES7.CasesG

/-! Reducción a las 151 fórmulas simbólicas G(k, h), incluidas las nueve de k = 0.

`FullG` cierra k = 0 con los módulos F3 a F11 de Uyar, que ocupan decenas de GB. Aquí esos nueve
casos se tratan como los demás, con `GenG.Unsat 0 h`, y no hace falta el tipo `Contact`. De los
certificados grandes de Uyar solo queda T24, a través de `terminal`. -/

namespace ES7
open Finset Frame

/-- Un voraz con 24 rechazados cumple alguna de las 151 fórmulas. -/
theorem Frame.Witnesses.atMost23_symbolic {S : Finset Point} {F : Frame S} {K R : Finset ℝ}
    (w : F.Witnesses K R) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) (u : ∀ k h, AdmissibleG k h → GenG.Unsat k h) : R.card ≤ 23 := by
  by_contra! h
  obtain ⟨X,_,xr,sz⟩ := exists_subsuperset_card_eq (Finset.empty_subset R)
    (by simp : (∅ : Finset ℝ).card ≤ 24) (show 24 ≤ R.card by omega)
  obtain ⟨k,n,_,hk,lo,hi,D,_⟩ := (w.subset xr).contactG gp avoid term sz
  obtain ⟨v,hv⟩ := D.realise
  exact u k n ⟨hk,lo,hi⟩ v hv

/-- Una raíz, 46 retenidos y 23 rechazados: como mucho 70 puntos sin heptágono. -/
theorem seven_of_symbolic_all
    (terminal : ∀ {S : Finset Point} (F : Frame S),
      GeneralPosition S → ¬ HasHeptagon S → F.Terminal)
    (u : ∀ k h, AdmissibleG k h → GenG.Unsat k h)
    (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card) (gp : GeneralPosition S) : HasHeptagon S := by
  by_contra no
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  obtain ⟨K,R,w,hkr⟩ := greedy F no F.Q Subset.rfl
  have term := terminal F gp no
  have kept := balanced_bound gp term w.bal
  have rejected := w.atMost23_symbolic gp no term u
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

/-- Los nueve casos de k = 0 y los 142 de `CasesG` son todos los admisibles. -/
theorem allUnsat (u : CasesG GenG.Unsat)
    (f3 : GenG.Unsat 0 3) (f4 : GenG.Unsat 0 4) (f5 : GenG.Unsat 0 5) (f6 : GenG.Unsat 0 6)
    (f7 : GenG.Unsat 0 7) (f8 : GenG.Unsat 0 8) (f9 : GenG.Unsat 0 9) (f10 : GenG.Unsat 0 10)
    (f11 : GenG.Unsat 0 11) (k h : ℕ) (a : AdmissibleG k h) : GenG.Unsat k h := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · have cases' : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by
      unfold AdmissibleG at a
      omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f3
    · exact f4
    · exact f5
    · exact f6
    · exact f7
    · exact f8
    · exact f9
    · exact f10
    · exact f11
  · exact CasesG.iff_forall.mp u k h pos a

end ES7

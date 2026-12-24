import ES7.Main45
import ES7.Refs69
import ES7.TerminalSame22
import ES7.AllG

/-! # ES(7) ≤ 69, a partir de las fórmulas

Como `seven_of_symbolic_70` (`../../leanK/ES7/Final70.lean`), con `kept44` en lugar de `kept45`: una
raíz, como mucho 44 retenidos y como mucho 23 rechazados. Todas las fórmulas son hipótesis explícitas:
las 151 de G, T24 (a través de `terminal`), las de `Same23Unsat`, y las de `Formulas69`.
**No es un resultado:** varias fórmulas siguen calculándose y casi ninguna de las nuevas tiene
certificado (`../../k45/README.md`). -/
namespace ES7
open Finset Frame

/-- El caso del mismo color se deduce de la cota más fuerte para 23.
El caso del color opuesto sigue usando la hipótesis terminal de Uyar. -/
theorem terminal_any_of_23 {S : Finset Point} {F : Frame S} (u : Same23Unsat)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) : F.TerminalAny := by
  intro K bal T sub c no x hx h
  have other : ∀ d, d ≠ c → ¬ F.Has (!d) T 5 := fun d ne => by
    rwa [show (!d) = c from (Bool.eq_not.mpr ne.symm).symm]
  rcases h with ⟨mx,d,st⟩ | ⟨mn,d,en⟩
  · by_cases dc : d = c
    · subst d
      have := terminal_same22 u gp avoid bal sub no hx (.inl ⟨mx,st⟩)
      omega
    have := term K bal T sub d (other d dc) x hx (.inl ⟨mx,st⟩)
    omega
  by_cases dc : d = c
  · subst d
    have := terminal_same22 u gp avoid bal sub no hx (.inr ⟨mn,en⟩)
    omega
  have := term K bal T sub d (other d dc) x hx (.inr ⟨mn,en⟩)
  omega

/-- El contexto de `kept44` para un conjunto equilibrado. -/
theorem Frame.Ctx.make {S : Finset Point} {F : Frame S} {K : Finset ℝ} (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) (u' : Same23Unsat)
    (bal : F.Balanced K) : Ctx F K where
  gp := gp
  avoid := avoid
  bal := bal
  anyK := fun T sub c no x hx h => terminal_any_of_23 u' gp avoid term K bal T sub c no x hx h
  same := fun _ sub _ no _ hx h => terminal_same22 u' gp avoid bal sub no hx h

theorem seven_of_symbolic_69
    (terminal : ∀ {S : Finset Point} (F : Frame S),
      GeneralPosition S → ¬ HasHeptagon S → F.Terminal)
    (u : ∀ k h, AdmissibleG k h → GenG.Unsat k h) (uS' : Same23Unsat)
    (uF : Formulas69)
    (S : Finset (ℝ × ℝ)) (size : 69 ≤ S.card) (gp : GeneralPosition S) : HasHeptagon S := by
  by_contra no
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  obtain ⟨K,R,w,hkr⟩ := greedy F no F.Q Subset.rfl
  have term := terminal F gp no
  have kept := (Ctx.make gp no term uS' w.bal).kept44 uF.refs
  have rejected := w.atMost23_symbolic gp no term u
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

end ES7

#print axioms ES7.seven_of_symbolic_69

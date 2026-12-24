import All151
import FullG
import ES7.AuditG

/-! **Cota 71 con T24 y F3 a F11 comprobados por el núcleo.** Usa los módulos de Ali Uyar sin
cambios. La evaluación nativa queda para las 142 fórmulas con k positivo. -/

namespace ES7

/-- Todo conjunto de 71 puntos del plano, sin tres alineados, contiene un heptágono convexo. -/
theorem convex_seven_of_71F (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S :=
  convex_seven_of_G_unsat positive S size gp

/-- El mismo resultado, con la hipótesis de los determinantes y el heptágono por extenso. -/
theorem erdos_szekeres_seven_71F (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ)) :=
  convex_seven_of_71F S size gp

end ES7

#check @ES7.erdos_szekeres_seven_71F
#native_audit ES7.erdos_szekeres_seven_71F 142

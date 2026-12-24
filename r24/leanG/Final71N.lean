import All151
import ES7.TerminalN
import ES7.AuditG

/-! **Cota 71, versión ligera.** La geometría (la de Ali Uyar y la reducción a las fórmulas G) la
comprueba el núcleo de Lean. T24 y las 151 fórmulas se comprueban por evaluación nativa de dos
programas cuya corrección está demostrada. -/

namespace ES7

/-- Todo conjunto de 71 puntos del plano, sin tres alineados, contiene un heptágono convexo. -/
theorem convex_seven_of_71N (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S :=
  seven_of_symbolic_all terminal_bound_native unsat151 S size gp

/-- El mismo resultado, con la hipótesis de los determinantes y el heptágono por extenso. -/
theorem erdos_szekeres_seven_71N (S : Finset (ℝ × ℝ)) (size : 71 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ)) :=
  convex_seven_of_71N S size gp

end ES7

#check @ES7.erdos_szekeres_seven_71N
#native_audit ES7.erdos_szekeres_seven_71N 152

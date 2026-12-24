import All151
import Kept69All
import ES7.TerminalN
import ES7.Final69
import ES7.AuditG

/-! **Cota 69.** La geometría (la de Ali Uyar, la reducción a las fórmulas G de Codex y la de los
retenidos de `../leanK` y `ES7/`) la comprueba el núcleo de Lean. T24, las 151 fórmulas G y las 61
de los retenidos se comprueban por evaluación nativa de programas cuya corrección está demostrada. -/

namespace ES7

/-- Todo conjunto de 69 puntos del plano, sin tres alineados, contiene un heptágono convexo. -/
theorem convex_seven_of_69N (S : Finset (ℝ × ℝ)) (size : 69 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S :=
  seven_of_symbolic_69 terminal_bound_native unsat151 same23Unsat formulas69
    S size gp

/-- El mismo resultado, con la hipótesis de los determinantes y el heptágono por extenso. -/
theorem erdos_szekeres_seven_69N (S : Finset (ℝ × ℝ)) (size : 69 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ)) :=
  convex_seven_of_69N S size gp

end ES7

#check @ES7.erdos_szekeres_seven_69N
#native_audit ES7.erdos_szekeres_seven_69N 213

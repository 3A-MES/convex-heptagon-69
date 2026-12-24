import ES7.Final69
import KCert.S20_0
import KCert.Y0_12
import KCert.M23_3
import KCert.M23_4
import KCert.M23_5
import KCert.M23_6
import KCert.M23_7
import KCert.M23_8
import KCert.M23_9
import KCert.M23_10
import KCert.M23_11
import LCert.AB19_10
import LCert.V_3
import LCert.V_4
import LCert.S23_3
import LCert.S23_4
import LCert.S23_5
import LCert.S23_6
import LCert.S23_7
import LCert.S23_8
import LCert.S23_9
import LCert.S23_10
import LCert.S23_11
import LCert.KR_3_4
import LCert.KR_4_4
import LCert.KR_5_4
import LCert.KR_3_5
import LCert.KR_4_5
import LCert.KR_5_5
import LCert.KR_6_5
import LCert.KR_3_6
import LCert.KR_4_6
import LCert.KR_5_6
import LCert.KR_6_6
import LCert.KR_7_6
import LCert.R_3_1_1
import LCert.R_3_2_1
import LCert.R_3_3_1
import LCert.R_4_2_1
import LCert.R_4_3_1
import LCert.R_5_2_2
import LCert.R_5_3_1
import LCert.R_6_3_2
import LCert.R_6_4_1
import LCert.R_7_3_3
import LCert.R_7_4_2
import LCert.R_7_5_1
import LCert.R_8_4_3
import LCert.R_8_5_2
import LCert.R_8_6_1
import LCert.R_9_4_4
import LCert.R_9_5_3
import LCert.R_9_6_2
import LCert.R_10_5_4
import LCert.R_10_6_3
import LCert.R_11_5_5
import LCert.R_11_6_4
import LCert.Dc11_12
import LCert.Dt11_12
import LCert.Dc12_11
import LCert.Dt12_11

/-! Las fórmulas de `Formulas69` y `Same23Unsat` son insatisfacibles. Cada `LCert.X` contiene su
certificado y el teorema; los genera y compila `final69.py`. `KCert.X` son los de la cota 70. -/

namespace ES7

theorem same23Unsat : Same23Unsat where
  s := fun h lo hi => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h =
      7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    exacts [LCert.S23_3, LCert.S23_4, LCert.S23_5, LCert.S23_6, LCert.S23_7, LCert.S23_8,
      LCert.S23_9, LCert.S23_10, LCert.S23_11]
  y := KCert.Y0_12

theorem formulas69 : Formulas69 where
  marks := fun h m m4 m6 lo hi => by
    obtain rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 := by omega
    · obtain rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 := by omega
      exacts [LCert.KR_3_4, LCert.KR_4_4, LCert.KR_5_4]
    · obtain rfl | rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
      exacts [LCert.KR_3_5, LCert.KR_4_5, LCert.KR_5_5, LCert.KR_6_5]
    · obtain rfl | rfl | rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
      exacts [LCert.KR_3_6, LCert.KR_4_6, LCert.KR_5_6, LCert.KR_6_6, LCert.KR_7_6]
  vm := fun h lo hi => by
    obtain rfl | rfl : h = 3 ∨ h = 4 := by omega
    exacts [LCert.V_3, LCert.V_4]
  f := fun h a a1 a6 lo hi le sel => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
      omega
    · obtain rfl : h = 3 := by omega
      exact LCert.R_3_1_1
    · obtain rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 := by omega
      exacts [LCert.R_3_2_1, LCert.R_4_2_1, LCert.R_5_2_2]
    · obtain rfl | rfl | rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
      exacts [LCert.R_3_3_1, LCert.R_4_3_1, LCert.R_5_3_1, LCert.R_6_3_2, LCert.R_7_3_3]
    · obtain rfl | rfl | rfl | rfl : h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
      exacts [LCert.R_6_4_1, LCert.R_7_4_2, LCert.R_8_4_3, LCert.R_9_4_4]
    · obtain rfl | rfl | rfl | rfl | rfl : h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
      exacts [LCert.R_7_5_1, LCert.R_8_5_2, LCert.R_9_5_3, LCert.R_10_5_4, LCert.R_11_5_5]
    · obtain rfl | rfl | rfl | rfl : h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
      exacts [LCert.R_8_6_1, LCert.R_9_6_2, LCert.R_10_6_3, LCert.R_11_6_4]
  m23 := fun h lo hi => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h =
      7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    exacts [KCert.M23_3, KCert.M23_4, KCert.M23_5, KCert.M23_6, KCert.M23_7, KCert.M23_8,
      KCert.M23_9, KCert.M23_10, KCert.M23_11]
  s20 := KCert.S20_0
  ab := LCert.AB19_10
  d11 := fun b => by
    cases b
    exacts [LCert.Dt11_12, LCert.Dc11_12]
  d12 := fun b => by
    cases b
    exacts [LCert.Dt12_11, LCert.Dc12_11]

end ES7

#print axioms ES7.formulas69

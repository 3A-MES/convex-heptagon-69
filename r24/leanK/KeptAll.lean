import ES7.Kept45
import KCert.S20_0
import KCert.S24_4
import KCert.S24_5
import KCert.S24_6
import KCert.S24_7
import KCert.S24_8
import KCert.S24_9
import KCert.S24_10
import KCert.S24_11
import KCert.Y0_12
import KCert.C23_4
import KCert.C23_5
import KCert.C23_6
import KCert.M23_3
import KCert.M23_4
import KCert.M23_5
import KCert.M23_6
import KCert.M23_7
import KCert.M23_8
import KCert.M23_9
import KCert.M23_10
import KCert.M23_11
import KCert.Dc12_12
import KCert.Dt12_12

/-! Las 24 fórmulas de `KeptUnsat` son insatisfacibles. Cada `KCert.X` contiene su certificado y
el teorema; los genera y compila `final70.py`. -/

namespace ES7

theorem keptUnsat : KeptUnsat where
  s := fun h lo hi => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    exacts [KCert.S24_4, KCert.S24_5, KCert.S24_6, KCert.S24_7, KCert.S24_8, KCert.S24_9,
      KCert.S24_10, KCert.S24_11]
  y := KCert.Y0_12
  three := KCert.S20_0
  c := fun x lo hi => by
    obtain rfl | rfl | rfl : x = 4 ∨ x = 5 ∨ x = 6 := by omega
    exacts [KCert.C23_4, KCert.C23_5, KCert.C23_6]
  m := fun h lo hi => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    exacts [KCert.M23_3, KCert.M23_4, KCert.M23_5, KCert.M23_6, KCert.M23_7, KCert.M23_8,
      KCert.M23_9, KCert.M23_10, KCert.M23_11]
  d := fun b => by
    cases b
    exacts [KCert.Dt12_12, KCert.Dc12_12]

end ES7

#print axioms ES7.keptUnsat

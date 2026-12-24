import ES7.AllG
import GCert.G0_3
import GCert.G0_4
import GCert.G0_5
import GCert.G0_6
import GCert.G0_7
import GCert.G0_8
import GCert.G0_9
import GCert.G0_10
import GCert.G0_11
import GCert.G1_2
import GCert.G1_3
import GCert.G1_4
import GCert.G1_5
import GCert.G1_6
import GCert.G1_7
import GCert.G1_8
import GCert.G1_9
import GCert.G1_10
import GCert.G1_11
import GCert.G2_1
import GCert.G2_2
import GCert.G2_3
import GCert.G2_4
import GCert.G2_5
import GCert.G2_6
import GCert.G2_7
import GCert.G2_8
import GCert.G2_9
import GCert.G2_10
import GCert.G2_11
import GCert.G3_1
import GCert.G3_2
import GCert.G3_3
import GCert.G3_4
import GCert.G3_5
import GCert.G3_6
import GCert.G3_7
import GCert.G3_8
import GCert.G3_9
import GCert.G3_10
import GCert.G3_11
import GCert.G4_1
import GCert.G4_2
import GCert.G4_3
import GCert.G4_4
import GCert.G4_5
import GCert.G4_6
import GCert.G4_7
import GCert.G4_8
import GCert.G4_9
import GCert.G4_10
import GCert.G4_11
import GCert.G5_1
import GCert.G5_2
import GCert.G5_3
import GCert.G5_4
import GCert.G5_5
import GCert.G5_6
import GCert.G5_7
import GCert.G5_8
import GCert.G5_9
import GCert.G5_10
import GCert.G5_11
import GCert.G6_1
import GCert.G6_2
import GCert.G6_3
import GCert.G6_4
import GCert.G6_5
import GCert.G6_6
import GCert.G6_7
import GCert.G6_8
import GCert.G6_9
import GCert.G6_10
import GCert.G6_11
import GCert.G7_1
import GCert.G7_2
import GCert.G7_3
import GCert.G7_4
import GCert.G7_5
import GCert.G7_6
import GCert.G7_7
import GCert.G7_8
import GCert.G7_9
import GCert.G7_10
import GCert.G7_11
import GCert.G8_1
import GCert.G8_2
import GCert.G8_3
import GCert.G8_4
import GCert.G8_5
import GCert.G8_6
import GCert.G8_7
import GCert.G8_8
import GCert.G8_9
import GCert.G8_10
import GCert.G8_11
import GCert.G9_1
import GCert.G9_2
import GCert.G9_3
import GCert.G9_4
import GCert.G9_5
import GCert.G9_6
import GCert.G9_7
import GCert.G9_8
import GCert.G9_9
import GCert.G9_10
import GCert.G10_1
import GCert.G10_2
import GCert.G10_3
import GCert.G10_4
import GCert.G10_5
import GCert.G10_6
import GCert.G10_7
import GCert.G10_8
import GCert.G10_9
import GCert.G11_1
import GCert.G11_2
import GCert.G11_3
import GCert.G11_4
import GCert.G11_5
import GCert.G11_6
import GCert.G11_7
import GCert.G11_8
import GCert.G12_1
import GCert.G12_2
import GCert.G12_3
import GCert.G12_4
import GCert.G12_5
import GCert.G12_6
import GCert.G12_7
import GCert.G13_1
import GCert.G13_2
import GCert.G13_3
import GCert.G13_4
import GCert.G13_5
import GCert.G13_6
import GCert.G14_1
import GCert.G14_2
import GCert.G14_3
import GCert.G14_4
import GCert.G14_5
import GCert.G15_1
import GCert.G15_2
import GCert.G15_3
import GCert.G15_4
import GCert.G16_1
import GCert.G16_2
import GCert.G16_3
import GCert.G17_1
import GCert.G17_2
import GCert.G18_1

/-! Las 151 fórmulas G(k, h) son insatisfacibles. Cada `GCert.Gk_h` contiene su certificado y el
teorema correspondiente; los genera y compila `final71.py`. -/

namespace ES7

/-- Los 142 casos con k positivo. -/
theorem positive : CasesG GenG.Unsat where
  g01_02 := GCert.g1_2
  g01_03 := GCert.g1_3
  g01_04 := GCert.g1_4
  g01_05 := GCert.g1_5
  g01_06 := GCert.g1_6
  g01_07 := GCert.g1_7
  g01_08 := GCert.g1_8
  g01_09 := GCert.g1_9
  g01_10 := GCert.g1_10
  g01_11 := GCert.g1_11
  g02_01 := GCert.g2_1
  g02_02 := GCert.g2_2
  g02_03 := GCert.g2_3
  g02_04 := GCert.g2_4
  g02_05 := GCert.g2_5
  g02_06 := GCert.g2_6
  g02_07 := GCert.g2_7
  g02_08 := GCert.g2_8
  g02_09 := GCert.g2_9
  g02_10 := GCert.g2_10
  g02_11 := GCert.g2_11
  g03_01 := GCert.g3_1
  g03_02 := GCert.g3_2
  g03_03 := GCert.g3_3
  g03_04 := GCert.g3_4
  g03_05 := GCert.g3_5
  g03_06 := GCert.g3_6
  g03_07 := GCert.g3_7
  g03_08 := GCert.g3_8
  g03_09 := GCert.g3_9
  g03_10 := GCert.g3_10
  g03_11 := GCert.g3_11
  g04_01 := GCert.g4_1
  g04_02 := GCert.g4_2
  g04_03 := GCert.g4_3
  g04_04 := GCert.g4_4
  g04_05 := GCert.g4_5
  g04_06 := GCert.g4_6
  g04_07 := GCert.g4_7
  g04_08 := GCert.g4_8
  g04_09 := GCert.g4_9
  g04_10 := GCert.g4_10
  g04_11 := GCert.g4_11
  g05_01 := GCert.g5_1
  g05_02 := GCert.g5_2
  g05_03 := GCert.g5_3
  g05_04 := GCert.g5_4
  g05_05 := GCert.g5_5
  g05_06 := GCert.g5_6
  g05_07 := GCert.g5_7
  g05_08 := GCert.g5_8
  g05_09 := GCert.g5_9
  g05_10 := GCert.g5_10
  g05_11 := GCert.g5_11
  g06_01 := GCert.g6_1
  g06_02 := GCert.g6_2
  g06_03 := GCert.g6_3
  g06_04 := GCert.g6_4
  g06_05 := GCert.g6_5
  g06_06 := GCert.g6_6
  g06_07 := GCert.g6_7
  g06_08 := GCert.g6_8
  g06_09 := GCert.g6_9
  g06_10 := GCert.g6_10
  g06_11 := GCert.g6_11
  g07_01 := GCert.g7_1
  g07_02 := GCert.g7_2
  g07_03 := GCert.g7_3
  g07_04 := GCert.g7_4
  g07_05 := GCert.g7_5
  g07_06 := GCert.g7_6
  g07_07 := GCert.g7_7
  g07_08 := GCert.g7_8
  g07_09 := GCert.g7_9
  g07_10 := GCert.g7_10
  g07_11 := GCert.g7_11
  g08_01 := GCert.g8_1
  g08_02 := GCert.g8_2
  g08_03 := GCert.g8_3
  g08_04 := GCert.g8_4
  g08_05 := GCert.g8_5
  g08_06 := GCert.g8_6
  g08_07 := GCert.g8_7
  g08_08 := GCert.g8_8
  g08_09 := GCert.g8_9
  g08_10 := GCert.g8_10
  g08_11 := GCert.g8_11
  g09_01 := GCert.g9_1
  g09_02 := GCert.g9_2
  g09_03 := GCert.g9_3
  g09_04 := GCert.g9_4
  g09_05 := GCert.g9_5
  g09_06 := GCert.g9_6
  g09_07 := GCert.g9_7
  g09_08 := GCert.g9_8
  g09_09 := GCert.g9_9
  g09_10 := GCert.g9_10
  g10_01 := GCert.g10_1
  g10_02 := GCert.g10_2
  g10_03 := GCert.g10_3
  g10_04 := GCert.g10_4
  g10_05 := GCert.g10_5
  g10_06 := GCert.g10_6
  g10_07 := GCert.g10_7
  g10_08 := GCert.g10_8
  g10_09 := GCert.g10_9
  g11_01 := GCert.g11_1
  g11_02 := GCert.g11_2
  g11_03 := GCert.g11_3
  g11_04 := GCert.g11_4
  g11_05 := GCert.g11_5
  g11_06 := GCert.g11_6
  g11_07 := GCert.g11_7
  g11_08 := GCert.g11_8
  g12_01 := GCert.g12_1
  g12_02 := GCert.g12_2
  g12_03 := GCert.g12_3
  g12_04 := GCert.g12_4
  g12_05 := GCert.g12_5
  g12_06 := GCert.g12_6
  g12_07 := GCert.g12_7
  g13_01 := GCert.g13_1
  g13_02 := GCert.g13_2
  g13_03 := GCert.g13_3
  g13_04 := GCert.g13_4
  g13_05 := GCert.g13_5
  g13_06 := GCert.g13_6
  g14_01 := GCert.g14_1
  g14_02 := GCert.g14_2
  g14_03 := GCert.g14_3
  g14_04 := GCert.g14_4
  g14_05 := GCert.g14_5
  g15_01 := GCert.g15_1
  g15_02 := GCert.g15_2
  g15_03 := GCert.g15_3
  g15_04 := GCert.g15_4
  g16_01 := GCert.g16_1
  g16_02 := GCert.g16_2
  g16_03 := GCert.g16_3
  g17_01 := GCert.g17_1
  g17_02 := GCert.g17_2
  g18_01 := GCert.g18_1

/-- Todos los casos admisibles. -/
theorem unsat151 (k h : ℕ) (a : AdmissibleG k h) : GenG.Unsat k h :=
  allUnsat positive GCert.g0_3 GCert.g0_4 GCert.g0_5 GCert.g0_6 GCert.g0_7 GCert.g0_8
    GCert.g0_9 GCert.g0_10 GCert.g0_11 k h a

end ES7

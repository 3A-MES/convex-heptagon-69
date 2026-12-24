import ES7.AuditG
import SymL

/-! Pruebas de `#native_audit`: cada axioma de abajo imita una evaluación nativa y la auditoría
debe rechazarlo. El último tiene la forma correcta y un certificado falso: lo descubre
`#native_recheck`. No forma parte de ninguna demostración. -/

namespace VerifyAudit

def text : String := "x"
def computed : String := "x" ++ "y"

axiom A._native.shape : decide (GenG.checkS 1 2 text = true ∨ True) = true
theorem shape : decide (GenG.checkS 1 2 text = true ∨ True) = true := A._native.shape
/-- error: Dependencia inesperada (forma) -/
#guard_msgs (substring := true) in #native_audit shape 1

axiom A._native.negated : decide (GenG.checkS 1 2 text = false) = true
theorem negated : decide (GenG.checkS 1 2 text = false) = true := A._native.negated
/-- error: Dependencia inesperada (forma) -/
#guard_msgs (substring := true) in #native_audit negated 1

axiom A._native.wrapped : decide ((GenG.checkS 1 2 text || true) = true) = true
theorem wrapped : decide ((GenG.checkS 1 2 text || true) = true) = true := A._native.wrapped
/-- error: Dependencia inesperada (comprobador) -/
#guard_msgs (substring := true) in #native_audit wrapped 1

axiom A._native.other : decide (GenG.checkS 1 2 computed = true) = true
theorem other : decide (GenG.checkS 1 2 computed = true) = true := A._native.other
/-- error: Dependencia inesperada (certificado) -/
#guard_msgs (substring := true) in #native_audit other 1

/-! Certificados en trozos: todos tienen que ser textos literales. -/

axiom A._native.parts : decide (Sym.checkL (α := Nat) [] [text, computed] = true) = true
theorem parts : decide (Sym.checkL (α := Nat) [] [text, computed] = true) = true := A._native.parts
/-- error: Dependencia inesperada (certificado) -/
#guard_msgs (substring := true) in #native_audit parts 1

axiom A._native.append : decide (Sym.checkL (α := Nat) [] ([text] ++ [text]) = true) = true
theorem append : decide (Sym.checkL (α := Nat) [] ([text] ++ [text]) = true) = true := A._native.append
/-- error: Dependencia inesperada (certificado) -/
#guard_msgs (substring := true) in #native_audit append 1

axiom A._native.two : decide (Sym.checkL (α := Nat) [] [text, text] = true) = true
theorem two : Sym.Unsat (α := Nat) [] := Sym.checkL_sound (certs := [text, text]) (of_decide_eq_true A._native.two)
/-- info: VerifyAudit.two: propext, Classical.choice, Quot.sound y 1 evaluaciones nativas (1 de Sym.checkL) -/
#guard_msgs (substring := true) in #native_audit two 1
/-- error: VerifyAudit.A._native.two es falso: la evaluación no da true -/
#guard_msgs (substring := true) in #native_recheck two

axiom A._native.open (s : String) : decide (GenG.checkS 1 2 s = true) = true
theorem «open» : decide (GenG.checkS 1 2 text = true) = true := A._native.open text
/-- error: Dependencia inesperada (forma) -/
#guard_msgs (substring := true) in #native_audit «open» 1

axiom A.name : decide (GenG.checkS 1 2 text = true) = true
theorem name : decide (GenG.checkS 1 2 text = true) = true := A.name
/-- error: Dependencia inesperada (nombre) -/
#guard_msgs (substring := true) in #native_audit name 1

axiom A._native.false : decide (GenG.checkS 1 2 text = true) = true
theorem wrong : GenG.Unsat 1 2 := GenG.checkS_sound (cert := text) (of_decide_eq_true A._native.false)
/-- error: Se esperaban 2 evaluaciones nativas y hay 1 -/
#guard_msgs (substring := true) in #native_audit wrong 2
/-- info: VerifyAudit.wrong: propext, Classical.choice, Quot.sound y 1 evaluaciones nativas -/
#guard_msgs (substring := true) in #native_audit wrong 1
/-- error: VerifyAudit.A._native.false es falso: la evaluación no da true -/
#guard_msgs (substring := true) in #native_recheck wrong

end VerifyAudit

import CheckG
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Meta.Native

/-! `#native_audit t n` comprueba que `t` depende solo de los tres axiomas habituales y de
exactamente n evaluaciones nativas. De cada una exige:

* que el axioma se llame como los de `native_decide` y no tenga parámetros de universo;
* que afirme `decide (f a₁ … aₘ = true) = true`, con la instancia `instDecidableEqBool` y nada más
  alrededor, donde `f` es uno de los comprobadores de `nativeCheckers` con todos sus argumentos;
* que el último argumento, el certificado, sea una constante definida como un texto literal o,
  en `Sym.checkL`, una lista de constantes así;
* que la corrección de `f` sea un teorema que solo use los tres axiomas habituales.

También cuenta las fórmulas distintas. `#native_list t` escribe la fórmula de cada evaluación.

`#native_recheck t` vuelve a ejecutar todas las evaluaciones. Tarda lo mismo que compilarlas. -/

open Lean Meta Elab Command

/-- Comprobadores admitidos: función, teorema de corrección y número de argumentos. -/
def nativeCheckers : List (Name × Name × Nat) :=
  [(``GenG.checkS, ``GenG.checkS_sound, 3), (`NativeRUP.check, `NativeRUP.sound, 2),
   (`Sym.check, `Sym.check_sound, 5), (`Sym.checkL, `Sym.checkL_sound, 5)]

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Si `t` es exactamente `decide (x = true) = true`, devuelve `x`. -/
def decideTrue? (t : Expr) : Option Expr := do
  let (ty, d, r) ← t.eq?
  guard (ty.isConstOf ``Bool && r.isConstOf ``true && d.isAppOfArity ``Decidable.decide 2)
  let (ty, x, r) ← d.appFn!.appArg!.eq?
  guard (ty.isConstOf ``Bool && r.isConstOf ``true)
  guard (d.appArg! == mkApp2 (mkConst ``instDecidableEqBool) x r)
  return x

structure NativeUse where
  ax : Name
  /-- lo que se evalúa: `decide (f a₁ … aₘ = true)` -/
  goal : Expr
  checker : Name
  /-- los argumentos salvo el certificado -/
  formula : Array Expr

/-- Las evaluaciones nativas de las que depende `t`, ya comprobadas. -/
def nativeUses (t : Name) : CommandElabM (Array NativeUse) := do
  let env ← getEnv
  let extra := (← collectAxioms t).filter (!standardAxioms.contains ·)
  let uses ← extra.mapM fun a => do
    let some (.axiomInfo i) := env.find? a | throwError "{a} no es un axioma"
    let bad {β} (why : String) : CommandElabM β :=
      throwError "Dependencia inesperada ({why}): {a} : {i.type}"
    unless a.components.contains `_native && i.levelParams.isEmpty do bad "nombre"
    if i.type.hasFVar || i.type.hasMVar || i.type.hasLooseBVars then bad "no es cerrado"
    let some x := decideTrue? i.type | bad "forma"
    let some f := x.getAppFn.constName? | bad "función"
    let some (_, _, m) := nativeCheckers.find? (·.1 == f) | bad "comprobador"
    unless x.getAppNumArgs == m do bad "argumentos"
    let certs ← if f != `Sym.checkL then pure [x.appArg!] else
      let some (ty, cs) := x.appArg!.listLit? | bad "certificado"
      unless ty.isConstOf ``String do bad "certificado"
      pure cs
    for e in certs do
      let some c := e.constName? | bad "certificado"
      let some (.defnInfo d) := env.find? c | bad "certificado"
      unless d.type.isConstOf ``String && d.value matches .lit (.strVal _) do bad "certificado"
    return { ax := a, goal := i.type.appFn!.appArg!, checker := f, formula := x.getAppArgs.pop }
  for (f, sound, _) in nativeCheckers do
    if uses.any (·.checker == f) then
      let some (.thmInfo _) := env.find? sound | throwError "{sound} no es un teorema"
      let more := (← collectAxioms sound).filter (!standardAxioms.contains ·)
      unless more.isEmpty do throwError "{sound} usa otros axiomas: {more}"
  return uses

elab "#native_audit " id:ident n:num : command => do
  let t ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let us ← nativeUses t
  unless us.size == n.getNat do
    throwError "Se esperaban {n.getNat} evaluaciones nativas y hay {us.size}"
  let parts := nativeCheckers.filterMap fun (f, _, _) =>
    let k := (us.filter (·.checker == f)).size
    if k == 0 then none else some s!"{k} de {f}"
  let different := us.foldl (init := (#[] : Array (Array Expr))) fun s u =>
    if s.contains u.formula then s else s.push u.formula
  logInfo m!"{t}: propext, Classical.choice, Quot.sound y {us.size} evaluaciones nativas \
    ({", ".intercalate parts}), con {different.size} fórmulas distintas"

elab "#native_list " id:ident : command => do
  let t ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let us ← nativeUses t
  let lines ← us.mapM fun u => liftTermElabM do
    let shown ← u.formula.filterM fun e => do
      return !(← isType e) && (← isClass? (← inferType e)).isNone
    return s!"{u.checker} {" ".intercalate (← shown.mapM fun e => return s!"{← ppExpr e}").toList}"
  logInfo m!"{"\n".intercalate (lines.qsort (· < ·)).toList}"

set_option maxHeartbeats 0 in
elab "#native_recheck " id:ident : command => do
  let t ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let us ← nativeUses t
  for u in us do
    match ← liftTermElabM <| withoutModifyingEnv <| nativeEqTrue `native_recheck u.goal with
    | .success _ => pure ()
    | .notTrue => throwError "{u.ax} es falso: la evaluación no da true"
  logInfo m!"{t}: repetidas {us.size} evaluaciones nativas; todas dan true"

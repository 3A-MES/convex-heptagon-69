import CheckG
import Lean.Elab.Command
import Lean.AddDecl

/-! Refutación de una conjunción de cláusulas de `CompileRUP.header` (Ali Uyar) por evaluación
nativa. `CompileRUP.shard` da la misma conclusión con términos que comprueba el núcleo, pero T24
ocupa así unos 16 GB. Esta vía sirve para una comprobación rápida; no sustituye a la otra.

`Blocks v bs` dice lo mismo que `Inputs v`, con las cláusulas como listas de números. El literal x
es la variable x/2, negada si x es impar, igual que en `CompileRUP.denial`. -/

namespace NativeRUP
open Std.Sat Std.Tactic.BVDecide

def Den (v : Nat → Prop) (x : Nat) : Prop := if x % 2 = 0 then v (x/2) → False else v (x/2)

def Row (v : Nat → Prop) : List Nat → Prop
  | [] => False
  | x :: xs => Den v x → Row v xs

def Rows (v : Nat → Prop) : List (List Nat) → Prop
  | [] => True
  | r :: rs => Row v r ∧ Rows v rs

def Blocks (v : Nat → Prop) : List (List (List Nat)) → Prop
  | [] => True
  | b :: bs => Rows v b ∧ Blocks v bs

def clause (r : List Nat) : CNF.Clause Nat := .ofLiterals (r.map fun x => (x/2, x % 2 == 0))

def addRows : List (List Nat) → CNF Nat → CNF Nat
  | [], f => f
  | r :: rs, f => addRows rs (f.add (clause r))

def addBlocks : List (List (List Nat)) → CNF Nat → CNF Nat
  | [], f => f
  | b :: bs, f => addBlocks bs (addRows b f)

def check (bs : List (List (List Nat))) (cert : String) : Bool :=
  LRAT.check (GenG.decode cert) (addBlocks bs .empty)

open Classical in
noncomputable def val (v : Nat → Prop) (n : Nat) : Bool := decide (v n)

variable {v : Nat → Prop}

theorem row_mem {r : List Nat} (h : Row v r) : ∃ x ∈ r, ¬ Den v x := by
  induction r with
  | nil => exact h.elim
  | cons x xs ih =>
    by_cases d : Den v x
    · obtain ⟨y, m, hy⟩ := ih (h d)
      exact ⟨y, List.mem_cons_of_mem _ m, hy⟩
    · exact ⟨x, List.mem_cons_self, d⟩

theorem row_sat {r : List Nat} (h : Row v r) : (clause r).Sat (val v) := by
  obtain ⟨x, m, hx⟩ := row_mem h
  refine CNF.Clause.sat_of_mem_of_eq (lit := (x/2, x % 2 == 0)) ?_ ?_
  · rw [← CNF.Clause.mem_literals_iff, clause, CNF.Clause.literals_ofLiterals]
    exact List.mem_map.mpr ⟨x, m, rfl⟩
  · unfold Den at hx
    unfold val
    split at hx
    · rename_i e
      have : v (x/2) := Classical.byContradiction hx
      simp [this, e]
    · rename_i e
      simp [hx, e]

theorem rows_sat {rs : List (List Nat)} {f : CNF Nat} (h : Rows v rs) (hf : f.Sat (val v)) :
    (addRows rs f).Sat (val v) := by
  induction rs generalizing f with
  | nil => exact hf
  | cons r rs ih => exact ih h.2 (CNF.sat_add.mpr ⟨row_sat h.1, hf⟩)

theorem blocks_sat {bs : List (List (List Nat))} {f : CNF Nat} (h : Blocks v bs)
    (hf : f.Sat (val v)) : (addBlocks bs f).Sat (val v) := by
  induction bs generalizing f with
  | nil => exact hf
  | cons b bs ih => exact ih h.2 (rows_sat h.1 hf)

theorem sound {bs : List (List (List Nat))} {cert : String} (ok : check bs cert = true)
    (h : Blocks v bs) : False :=
  CNF.unsat_iff_not_sat.mp (LRAT.check_sound _ _ ok) (val v) (blocks_sat h CNF.sat_empty)

/-! ### Las filas del plan como listas, con la prueba de que son las de `Inputs` -/
open Lean Elab Command

def word (b : ByteArray) (i : Nat) : Nat :=
  let p := 4*i
  b[p]!.toNat + 256 * (b[p+1]!.toNat + 256 * (b[p+2]!.toNat + 256 * b[p+3]!.toNat))

/-- Sin extraer subtérminos: si no, el compilador crea una constante por cada celda de lista. -/
def compileData (d : Declaration) : CoreM Unit :=
  withOptions (·.setBool `compiler.extract_closed false) (addAndCompile d)

/-- Declara `base.rows` y `base.rows_ok : ∀ v, base.Inputs v → Blocks v base.rows`. -/
def declare (base : Name) (file : String) (per : Nat := 64) : CoreM Unit := do
  let b ← IO.FS.readBinFile file
  let ns := word b 0
  let ln := mkConst ``Nat
  let l1 := mkApp (mkConst ``List [0]) ln
  let l2 := mkApp (mkConst ``List [0]) l1
  let l3 := mkApp (mkConst ``List [0]) l2
  let list (t : Expr) (xs : Array Expr) : Expr :=
    xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) t x r) (mkApp (mkConst ``List.nil [0]) t)
  let val := .forallE `n ln (mkSort 0) .default
  let inputs := mkConst (base ++ `Inputs)
  let mut pos := 2
  let mut names : Array Name := #[]
  let mut proofs : Array Expr := #[]
  let nblocks := (ns + per - 1) / per
  for j in [:nblocks] do
    let mut rows : Array Expr := #[]
    let mut prf : Array Expr := #[]
    for i in [per*j : min ns (per*(j+1))] do
      let n := word b pos
      rows := rows.push (list ln ((Array.range n).map fun t => mkRawNatLit (word b (pos+1+t))))
      prf := prf.push (mkApp2 (mkConst (base ++ Name.mkSimple s!"r{i+1}")) (mkBVar 1) (mkBVar 0))
      pos := pos + n + 1
    let nm := base ++ Name.mkSimple s!"rows{j}"
    compileData <| .defnDecl {
      name := nm, levelParams := [], type := l2, value := list l1 rows, hints := .abbrev, safety := .safe }
    -- Rows v [r₁, …] = Row v r₁ ∧ (… ∧ True)
    let mut term := mkConst ``True.intro
    let mut rest : Expr := mkApp (mkConst ``List.nil [0]) l1
    for t in [:rows.size] do
      let i := rows.size - 1 - t
      term := mkApp4 (mkConst ``And.intro) (mkApp2 (mkConst ``Row) (mkBVar 1) rows[i]!)
        (mkApp2 (mkConst ``Rows) (mkBVar 1) rest) prf[i]! term
      rest := mkApp3 (mkConst ``List.cons [0]) l1 rows[i]! rest
    let pn := base ++ Name.mkSimple s!"rows{j}_ok"
    addDecl <| .thmDecl {
      name := pn
      levelParams := []
      type := .forallE `v val (.forallE `h (mkApp inputs (mkBVar 0))
        (mkApp2 (mkConst ``Rows) (mkBVar 1) (mkConst nm)) .default) .default
      value := .lam `v val (.lam `h (mkApp inputs (mkBVar 0)) term .default) .default }
    names := names.push nm
    proofs := proofs.push (mkApp2 (mkConst pn) (mkBVar 1) (mkBVar 0))
  let all := base ++ `rows
  compileData <| .defnDecl {
    name := all, levelParams := [], type := l3, value := list l2 (names.map mkConst), hints := .abbrev
    safety := .safe }
  let mut term := mkConst ``True.intro
  let mut rest : Expr := mkApp (mkConst ``List.nil [0]) l2
  for t in [:names.size] do
    let i := names.size - 1 - t
    term := mkApp4 (mkConst ``And.intro) (mkApp2 (mkConst ``Rows) (mkBVar 1) (mkConst names[i]!))
      (mkApp2 (mkConst ``Blocks) (mkBVar 1) rest) proofs[i]! term
    rest := mkApp3 (mkConst ``List.cons [0]) l2 (mkConst names[i]!) rest
  addDecl <| .thmDecl {
    name := base ++ `rows_ok
    levelParams := []
    type := .forallE `v val (.forallE `h (mkApp inputs (mkBVar 0))
      (mkApp2 (mkConst ``Blocks) (mkBVar 1) (mkConst all)) .default) .default
    value := .lam `v val (.lam `h (mkApp inputs (mkBVar 0)) term .default) .default }

end NativeRUP
#print axioms NativeRUP.sound

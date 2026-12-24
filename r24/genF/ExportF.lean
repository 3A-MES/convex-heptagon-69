import GenR
/-- `ExportF H Q VM POST COLA2 OPCIONES TAMAÑO COLA ANTES FICHERO`: escribe el cuerpo del CNF de `GenF.blocks` y
devuelve «variables cláusulas». OPCIONES: letras m (mezcla), p (primero) l (libres) y n (nada), o «-». Con la letra r
(regla de alternancia) la fórmula es la de `GenR.blocks`. -/
def main (args : List String) : IO Unit := do
  match args with
  | [h, q, vm, post, cola2, o, size, cola, antes, path] =>
    let p : GenF.Par := ⟨h.toNat!, q.toNat!, vm.toNat!, post.toNat!, cola2.toNat!, o.contains 'm',
      o.contains 'p', o.contains 'l', size.toNat!, cola.toNat!, o.contains 'n', antes.toNat!⟩
    let (nv, nc) ← Sym.exportCNF (if o.contains 'r' then GenR.blocks p else GenF.blocks p) path
    IO.println s!"{nv} {nc}"
  | _ => throw (IO.userError "uso: ExportF H Q VM POST COLA2 OPCIONES(m p l n r, o -) TAMAÑO COLA ANTES FICHERO")

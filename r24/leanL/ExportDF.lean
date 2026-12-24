import GenDF

def main (args : List String) : IO Unit := do
  match args with
  | [path] =>
    let (nv, nc) ← Sym.exportCNF GenDF.formula path
    IO.println s!"{nv} {nc}"
  | _ => throw (IO.userError "uso: ExportDF FICHERO")

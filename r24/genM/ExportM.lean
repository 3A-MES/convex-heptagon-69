import GenM
import GenA
import GenD
def main (args : List String) : IO Unit := do
  match args with
  | [task, size, h, path] =>
    let (nv, nc) ← match task with
      | "M" => Sym.exportCNF (GenM.blocks ⟨.M, size.toNat!, h.toNat!⟩) path
      | "S" => Sym.exportCNF (GenM.blocks ⟨.S, size.toNat!, h.toNat!⟩) path
      | "L" => Sym.exportCNF (GenM.blocks ⟨.L, size.toNat!, h.toNat!⟩) path
      | "C" => Sym.exportCNF (GenM.blocks ⟨.C, size.toNat!, h.toNat!⟩) path
      | "Dc" => Sym.exportCNF (GenD.blocks ⟨size.toNat!, h.toNat!, true⟩) path
      | "Dt" => Sym.exportCNF (GenD.blocks ⟨size.toNat!, h.toNat!, false⟩) path
      | "I" => Sym.exportCNF (GenA.blocks ⟨true, h.toNat!⟩) path
      | "Y" => Sym.exportCNF (GenA.blocks ⟨false, h.toNat!⟩) path
      | _ => throw (IO.userError "familia: M, S, L, C, Dc, Dt, I o Y")
    IO.println s!"{nv} {nc}"
  | _ => throw (IO.userError "uso: ExportM (M|S|L|C|Dc|Dt|I|Y) TAMAÑO H FICHERO")

import GenD

/-! El caso D(11,12,+) con los dos extremos interiores impuestos por las marcas.
    El orden de los bloques forma parte del certificado. -/
namespace GenDF

def param : GenD.Par := ⟨11, 12, true⟩
def l : GenD.L := ⟨true, .before 8 15⟩
def r : GenD.L := ⟨false, .before 10 26⟩
def extra : Sym.Block GenD.Atom := fun _ => [.clause [l], .clause [r]]
def formula : List (Sym.Block GenD.Atom) := GenD.blocks param ++ [extra]

private theorem add_units (bs : List (Sym.Block GenD.Atom)) (v : GenD.Atom → Prop)
    (ok : Sym.Input bs v) (hl : v (.before 8 15)) (hr : ¬ v (.before 10 26)) :
    Sym.Input (bs ++ [extra]) v := by
  have eq : Sym.clausesOf (bs ++ [extra]) = Sym.clausesOf bs ++ [[l], [r]] := by
    unfold Sym.clausesOf
    rw [List.flatMap_append] <;> rfl
  intro c hc
  rw [eq] at hc
  rcases List.mem_append.mp hc with hm | hm
  · exact ok c hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨l, by simp, by simpa [l] using hl⟩
  · exact ⟨r, by simp, by simpa [r] using hr⟩

theorem excluded (u : Sym.Unsat formula) (v : GenD.Atom → Prop)
    (ok : Sym.Input (GenD.blocks param) v)
    (hl : v (.before 8 15)) (hr : ¬ v (.before 10 26)) : False :=
  u v (add_units _ v ok hl hr)

end GenDF

import ES7.TerminalSame
import ES7.PassBound

/-! # Un conjunto equilibrado tiene como mucho 45 puntos

Con la cota terminal de Uyar y las fórmulas S, Y, C y D insatisfacibles, `kept45`. -/
noncomputable section
namespace ES7
open Finset Frame
variable {S : Finset Point} {F : Frame S} {K : Finset ℝ}

/-- Las fórmulas que excluyen 46 retenidos. Con x puntos de paso de cada color: x = 3 por S20 sin
altos; 4 ≤ x ≤ 6 por C; 7 ≤ x ≤ 11 por M con h ≤ x altos (y h ≥ 3, porque hay como mucho 20 bajos);
x ≥ 12 por D12. -/
structure KeptUnsat : Prop extends SameUnsat where
  three : Sym.Unsat (GenM.blocks ⟨.S,20,0⟩)
  c : ∀ x, 4 ≤ x → x ≤ 6 → Sym.Unsat (GenM.blocks ⟨.C,23,x⟩)
  m : ∀ h, 3 ≤ h → h ≤ 11 → Sym.Unsat (GenM.blocks ⟨.M,23,h⟩)
  d : ∀ b, Sym.Unsat (GenD.blocks ⟨12,12,b⟩)

theorem kept45 (u : KeptUnsat) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal) (bal : F.Balanced K) : K.card ≤ 45 := by
  have le := balanced_bound gp term bal
  by_contra! h
  obtain ⟨c,x,ct,tight⟩ := equality46 gp (terminal_any u.toSameUnsat gp avoid term) bal (by omega)
  obtain ⟨L,H,M,a,lk,hk,mk,_,_,hc,mc,x3,_,_,_,_,_,_,hp,mp⟩ := ct.data
  rcases Nat.lt_or_ge x 12 with small | big
  · rcases x3.eq_or_lt with e | gt
    · obtain ⟨D⟩ := (tight e.symm).sel gp avoid bal
      obtain ⟨v,hv⟩ := D.realise
      exact u.three v hv
    rcases Nat.lt_or_ge x 7 with s7 | b7
    · obtain ⟨D⟩ := ct.sel gp avoid bal (by omega)
      obtain ⟨v,hv⟩ := D.realise
      exact u.c x (by omega) (by omega) v hv
    obtain ⟨k,kx,⟨D⟩⟩ := ct.selM gp avoid bal u.three b7
    have lo : 23 - k ≤ 20 := D.names_le
    obtain ⟨v,hv⟩ := D.realise
    exact u.m k (by omega) (by omega) v hv
  have core : L ∪ H ⊆ K := union_subset lk hk
  have := pass_bound gp avoid bal u.d hk mk
    (fun i hi => ⟨(hp i hi).2.mono (insert_subset (hk hi) (union_subset lk mk)),(hp i hi).1⟩)
    (fun i hi => ⟨(mp i hi).2.mono (insert_subset (mk hi) core),(mp i hi).1⟩)
  omega

end ES7

#print axioms ES7.kept45

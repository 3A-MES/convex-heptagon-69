import GenA
import ES7.SymGood
import ES7.PassD
import ES7.Ordered

/-! # Los brazos cumplen la familia Y (`../genM/GenA.lean`)

`ArmY n`: cuatro puntos, `n` puntos que terminan una cinco-cadena de color `c`, un punto que
empieza una del otro color y sus otros cuatro. Hasta ese punto no termina ninguna cinco-cadena
del otro color. El color que la fórmula llama copa es `c`. -/
noncomputable section
namespace ES7
open Finset Frame

structure ArmY (n : ℕ) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  V : Finset ℝ
  bal : F.Balanced V
  c : Bool
  q : ℕ → ℝ
  mem : ∀ i < n + 9, q i ∈ V
  up : ∀ i j, i < j → j < n + 9 → q i < q j
  high : ∀ i, 4 ≤ i → i < 4 + n → F.Ends c V 5 (q i)
  noCap : ∀ j, j ≤ 4 + n → ¬ F.Ends (!c) V 5 (q j)
  starts : F.Starts (!c) V 5 (q (4+n))
  early : ∀ i j k, i < j → j < k → k < 5 → F.turn c (q i) (q j) (q k)
  late : ∀ i j k, 4 + n ≤ i → i < j → j < k → k < n + 9 → F.turn (!c) (q i) (q j) (q k)

namespace ArmY
open GenA Sym
variable {n : ℕ} (D : ArmY n) {i j k l : ℕ}

theorem KQ : D.V ⊆ D.F.Q := D.bal.1
theorem inQ (h : i < n + 9) : D.q i ∈ D.F.Q := D.KQ (D.mem i h)

def g (b : Bool) : Bool := b == D.c
theorem g_true : D.g true = D.c := by unfold g; cases D.c <;> rfl
theorem g_false : D.g false = !D.c := by unfold g; cases D.c <;> rfl
theorem g_not (b : Bool) : D.g (!b) = !D.g b := by unfold g; cases b <;> cases D.c <;> rfl

def val : Atom → Prop
  | .tru => True
  | .turn i j k => D.F.turn D.c (D.q i) (D.q j) (D.q k)
  | .incoming b i j d => D.F.inc D.V (D.g b) (d-1) (D.q i) (D.q j)
  | .outgoing b i j d => D.F.out D.V (D.g b) (d-1) (D.q i) (D.q j)
  | .ends b i l => ∃ x y, D.F.Path4 (D.g b) (D.q i) x y (D.q l)
  | .four b i k l => ∃ x, D.F.Path4 (D.g b) (D.q i) x (D.q k) (D.q l)

theorem rT : Sym.reads D.val GenA.T := by change D.val .tru; trivial
theorem rF : ¬ Sym.reads D.val GenA.F := by
  unfold GenA.F; rw [Sym.rNeg]; exact not_not.mpr D.rT
theorem addG (c : List GenA.L) : Sym.Good D.val (add c) ↔ Holds D.val c :=
  Good.filtered D.val D.rT D.rF c

theorem rTurn (i j k : ℕ) : Sym.reads D.val (GenA.turn i j k) ↔
    D.F.turn D.c (D.q i) (D.q j) (D.q k) := Iff.rfl

theorem rSign (b : Bool) (ij : i < j) (jk : j < k) (hk : k < n + 9) :
    Sym.reads D.val ((GenA.turn i j k).col b) ↔ D.F.turn (D.g b) (D.q i) (D.q j) (D.q k) := by
  rw [Sym.rCol,D.rTurn]
  cases b
  · rw [D.g_false]
    refine ⟨fun h => ?_,fun h h' => h'.flip h⟩
    exact (turn_cases D.gp D.c (D.inQ (by omega)) (D.inQ (by omega)) (D.inQ hk)
      (D.up _ _ ij (by omega)) (D.up _ _ jk hk)).resolve_left h
  · rw [D.g_true]; rfl

theorem incFour (b : Bool) (ij : i < j) (hj : j < n + 9) :
    ¬ D.F.inc D.V (D.g b) 4 (D.q i) (D.q j) := fun h =>
  D.bal.2 _ (h.witness D.KQ (D.mem i (by omega)) (D.mem j hj) (D.up _ _ ij hj)).1.has
theorem outFour (b : Bool) (ij : i < j) (hj : j < n + 9) :
    ¬ D.F.out D.V (D.g b) 4 (D.q i) (D.q j) := fun h =>
  D.bal.2 _ (h.witness D.KQ (D.mem i (by omega)) (D.mem j hj) (D.up _ _ ij hj)).1.has

theorem rInc (b : Bool) {d : ℕ} (d1 : 1 ≤ d) (d5 : d ≤ 5) (ij : i < j) (hj : j < n + 9) :
    Sym.reads D.val (GenA.inc b i j d) ↔ D.F.inc D.V (D.g b) (d-1) (D.q i) (D.q j) := by
  unfold GenA.inc
  split
  next h => rw [show d = 1 by omega]; exact iff_of_true D.rT inc.zero
  split
  next h => rw [show d = 5 by omega]; exact iff_of_false D.rF (D.incFour b ij hj)
  exact Iff.rfl

theorem rOut (b : Bool) {d : ℕ} (d1 : 1 ≤ d) (d5 : d ≤ 5) (ij : i < j) (hj : j < n + 9) :
    Sym.reads D.val (GenA.out b i j d) ↔ D.F.out D.V (D.g b) (d-1) (D.q i) (D.q j) := by
  unfold GenA.out
  split
  next h => rw [show d = 1 by omega]; exact iff_of_true D.rT out.zero
  split
  next h => rw [show d = 5 by omega]; exact iff_of_false D.rF (D.outFour b ij hj)
  exact Iff.rfl

theorem isH : isHigh ⟨false,n⟩ i = true ↔ 4 ≤ i ∧ i < 4 + n := by simp [isHigh]
theorem lastE : last ⟨false,n⟩ = 4 + n := by simp [last]

theorem sortedIn {t : List ℕ} {m : ℕ} (ht : t ∈ combs m (names ⟨false,n⟩)) :
    t.length = m ∧ t.Pairwise (· < ·) ∧ ∀ i ∈ t, i < n + 9 := by
  obtain ⟨len,sub⟩ := combo ht
  refine ⟨len,List.pairwise_lt_range.sublist sub,fun i hi => ?_⟩
  have := List.mem_range.mp (sub.subset hi)
  rw [lastE] at this; omega

theorem chainsBlock : Sym.Good D.val (bChains ⟨false,n⟩) := by
  unfold bChains
  simp only [Good.append,Good.flat]
  constructor
  · intro t ht
    obtain ⟨len,sub⟩ := combo ht
    match t, len with
    | [i,j,k], _ =>
      have s := List.pairwise_lt_range.sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      have hk := List.mem_range.mp (sub.subset (by simp : k ∈ [i,j,k]))
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,or_false,sg]
      exact D.early i j k s.1.1 s.2.1 hk
  · intro t ht
    obtain ⟨len,sub⟩ := combo ht
    match t, len with
    | [i,j,k], _ =>
      have s := (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h _) :
        (upto (last ⟨false,n⟩) (last ⟨false,n⟩ + 5)).Pairwise (· < ·)).sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      have hi := mem_upto.mp (sub.subset (by simp : i ∈ [i,j,k]))
      have hk := mem_upto.mp (sub.subset (by simp : k ∈ [i,j,k]))
      rw [lastE] at hi hk
      rw [D.addG]
      simp only [Sym.hCons,Sym.hNil,or_false,sg]
      rw [D.rSign _ s.1.1 s.2.1 (by omega),D.g_false]
      exact D.late i j k hi.1 s.1.1 s.2.1 (by omega)

theorem pairBlock (ij : i < j) (hj : j < n + 9) : Sym.Good D.val (bPair ⟨false,n⟩ i j) := by
  have lt := D.up _ _ ij hj
  have mi := D.mem i (by omega)
  have mj := D.mem j hj
  unfold bPair
  have down : ∀ b d, d ∈ [2,3,4] → Sym.Good D.val (add [(GenA.inc b i j d).neg,GenA.inc b i j (d-1)]) ∧
      Sym.Good D.val (add [(GenA.out b i j d).neg,GenA.out b i j (d-1)]) ∧
      Sym.Good D.val (add [(GenA.inc b i j d).neg,(GenA.out b i j (6-d)).neg]) := by
    intro b d hd
    have hd : 2 ≤ d ∧ d ≤ 4 := by simp at hd; omega
    simp only [D.addG,Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
    rw [D.rInc b (by omega) (by omega) ij hj,D.rInc b (by omega) (by omega) ij hj,
      D.rOut b (by omega) (by omega) ij hj,D.rOut b (by omega) (by omega) ij hj,
      D.rOut b (by omega) (by omega) ij hj]
    have e : d - 1 = (d-1-1)+1 := by omega
    refine ⟨imp_iff_not_or.mp fun h => ?_,imp_iff_not_or.mp fun h => ?_,not_and_or.mp fun h => ?_⟩
    · rw [e] at h; exact h.shrink
    · rw [e] at h; exact h.shrink
    have := glue h.1 h.2 D.KQ mi mj lt
    rw [show d-1+(6-d-1)+2 = 6 by omega] at this
    exact D.bal.2 _ this
  simp only [Good.append,Good.flat,Good.branch,Good.empty,implies_true,and_true,Good.decl,true_and,
    Bool.false_and,Bool.not_false,Bool.true_and,Bool.false_eq_true,false_imp_iff,isH,lastE,
    decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨fun b _ => ⟨⟨fun d hd => (down b d hd).1,fun d hd => (down b d hd).2.1⟩,
    fun d hd => (down b d hd).2.2⟩,fun h => ?_⟩,fun h => ⟨?_,fun e => ?_⟩⟩ <;>
    rw [D.addG] <;> simp only [Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
  · rw [D.rInc false (by omega) (by omega) ij hj,D.g_false]
    exact PassD.edge_out D.gp D.bal (D.high i h.1 h.2) mj lt
  · rw [D.rInc false (by omega) (by omega) ij hj,D.g_false]
    exact fun u => D.noCap j h (u.witness D.KQ mi mj lt).1
  · rw [D.rOut true (by omega) (by omega) ij hj,D.g_true]
    have := PassD.edge_in D.gp D.bal (c := !D.c) (b := D.q j) (by rw [e]; exact D.starts) mi lt
    rwa [Bool.not_not] at this

theorem growBlock (ij : i < j) (jk : j < k) (hk : k < n + 9) : Sym.Good D.val (bGrow i j k) := by
  unfold bGrow
  simp only [Good.flat,Good.append,D.addG,Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
  intro b _ d hd
  have hd : 1 ≤ d ∧ d ≤ 4 := by simp at hd; omega
  rw [D.rSign b ij jk hk,D.rInc b (by omega) (by omega) ij (by omega),
    D.rInc b (by omega) (by omega) jk hk,D.rOut b (by omega) (by omega) jk hk,
    D.rOut b (by omega) (by omega) ij (by omega)]
  have e : d + 1 - 1 = (d-1)+1 := by omega
  rw [e]
  by_cases t : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
  · exact ⟨.inr (imp_iff_not_or.mp fun h => h.next (D.mem i (by omega)) (D.up _ _ ij (by omega)) t),
      .inr (imp_iff_not_or.mp fun h => h.next (D.mem k hk) (D.up _ _ jk hk) t)⟩
  exact ⟨.inl t,.inl t⟩

theorem packetBlock (ij : i < j) (jk : j < k) (kl : k < l) (hl : l < n + 9) :
    Sym.Good D.val (bPacket ⟨false,n⟩ i j k l) := by
  have qi := D.inQ (show i < n + 9 by omega)
  have qj := D.inQ (show j < n + 9 by omega)
  have qk := D.inQ (show k < n + 9 by omega)
  have ql := D.inQ hl
  have ij' := D.up _ _ ij (by omega)
  have jk' := D.up _ _ jk (by omega)
  have kl' := D.up _ _ kl hl
  have ik' := ij'.trans jk'
  have jl' := jk'.trans kl'
  have cu := turn_cases D.gp D.c qi qj qk ij' jk'
  have cv := turn_cases D.gp D.c qi qj ql ij' jl'
  have cz := turn_cases D.gp D.c qj qk ql jk' kl'
  have cw := turn_cases D.gp D.c qi qk ql ik' kl'
  have s1 := fun b => skip_right (c := b) qi qj qk ql ij' jk' kl'
  have s2 := fun b => join (c := b) qi qj qk ql ij' jk' kl'
  have s3 := fun b => skip_left (c := b) qi qj qk ql ij' jk' kl'
  unfold bPacket
  simp only [Good.flat,Good.append,Good.branch,Good.empty,implies_true,and_true,true_and,Good.decl,
    Good.decl2,D.addG,Sym.hCons,Sym.hNil,Sym.rNeg,or_false]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [D.rTurn]
    · exact PassD.alternate (s1 D.c) (s1 (!D.c)) cu cw fun h h' => h'.flip h
    · exact PassD.alternate (fun a b => (s2 D.c a b).1) (fun a b => (s2 (!D.c) a b).1) cu cz
        fun h h' => h'.flip h
    · exact PassD.alternate (fun a b => (s2 D.c a b).2) (fun a b => (s2 (!D.c) a b).2) cu cz
        fun h h' => h'.flip h
    · exact PassD.alternate (s3 D.c) (s3 (!D.c)) cv cz fun h h' => h'.flip h
  · intro h
    simp only [Bool.and_eq_true,isH,lastE,decide_eq_true_eq] at h
    simp only [D.rTurn]
    by_contra! no
    have i1 := PassD.edge_out D.gp D.bal (D.high i h.1.1.1.1 h.1.1.1.2) (D.mem j (by omega)) ij'
    have i3 := (i1.next (D.mem i (by omega)) ij' (cu.resolve_left no.1)).next (D.mem j (by omega)) jk'
      (cz.resolve_left no.2)
    exact D.noCap l h.2 (i3.witness D.KQ (D.mem k (by omega)) (D.mem l hl) kl').1
  · intro b _
    have r4 : ∀ b i k l, Sym.reads D.val (pos (.four b i k l)) ↔
        ∃ x, D.F.Path4 (D.g b) (D.q i) x (D.q k) (D.q l) := fun _ _ _ _ => Iff.rfl
    have r5 : ∀ b i l, Sym.reads D.val (pos (.ends b i l)) ↔
        ∃ x y, D.F.Path4 (D.g b) (D.q i) x y (D.q l) := fun _ _ _ => Iff.rfl
    simp only [D.rSign b ij jk (by omega),D.rSign b jk kl hl,r4,r5]
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases a : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
      swap
      · exact .inl a
      by_cases e : D.F.turn (D.g b) (D.q j) (D.q k) (D.q l)
      swap
      · exact .inr (.inl e)
      exact .inr (.inr ⟨_,_,⟨qi,qj,qk,ql,ij',jk',kl',a,e⟩⟩)
    · by_cases a : D.F.turn (D.g b) (D.q i) (D.q j) (D.q k)
      swap
      · exact .inl a
      by_cases e : D.F.turn (D.g b) (D.q j) (D.q k) (D.q l)
      swap
      · exact .inr (.inl e)
      exact .inr (.inr ⟨_,⟨qi,qj,qk,ql,ij',jk',kl',a,e⟩⟩)
    · by_contra! no
      obtain ⟨⟨x,P⟩,e,⟨u,w,P'⟩⟩ := no
      rw [D.g_not] at P'
      exact clash54 D.avoid (show D.F.Path5 (D.g b) (D.q i) x (D.q j) (D.q k) (D.q l) from
        ⟨P.ma,P.mb,P.md,P.me,ql,P.lab,P.lbd,P.lde,kl',P.tabd,P.tbde,e⟩) P'

/-- **Enlace de la familia Y.** -/
theorem realise (D : ArmY n) : ∃ v, Sym.Input (blocks ⟨false,n⟩) v := by
  refine ⟨D.val,Input.of_blocks _ ?_⟩
  unfold blocks
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,List.not_mem_nil,
    false_imp_iff,implies_true,and_true]
  refine ⟨⟨⟨⟨?_,?_,D.chainsBlock⟩,?_⟩,?_⟩,?_⟩
  · intro c hc
    simp only [List.mem_cons,reduceCtorEq,Ev.clause.injEq,List.not_mem_nil,or_false,false_or] at hc
    subst hc
    exact ⟨T,by simp,D.rT⟩
  · unfold bTurns
    rw [Good.flat]
    intro t _
    split <;> simp
  · intro t ht
    obtain ⟨len,s,bd⟩ := sortedIn ht
    match t, len with
    | [i,j], _ =>
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at s
      exact D.pairBlock s.1 (bd j (by simp))
  · intro t ht
    obtain ⟨len,s,bd⟩ := sortedIn ht
    match t, len with
    | [i,j,k], _ =>
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      exact D.growBlock s.1.1 s.2.1 (bd k (by simp))
  · intro t ht
    obtain ⟨len,s,bd⟩ := sortedIn ht
    match t, len with
    | [i,j,k,l], _ =>
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      exact D.packetBlock s.1.1 s.2.1.1 s.2.2.1 (bd l (by simp))

end ArmY
end ES7

#print axioms ES7.ArmY.realise

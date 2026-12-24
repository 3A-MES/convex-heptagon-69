import ES7.GOrder

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j l : ℕ}

theorem sizeBound (D : ContactG k h) : N k h ≤ M := by
  obtain ⟨le,_,hi⟩ := D.highRange
  unfold N rightS b e M
  omega

theorem small (D : ContactG k h) (li : i < N k h) : i < M := li.trans_le (sizeBound D)

theorem tabL (t : Tabs k h) (i : ℕ) (lj : j < M) : t.L i j = live h i j := by
  rw [Tabs.L,Memo.get_eq]
  unfold M at *
  congr 1 <;> omega

theorem tabA (t : Tabs k h) (i : ℕ) (lj : j < M) : t.A i j = allowed k h i j := by
  rw [Tabs.A,Memo.get_eq]
  unfold M at *
  congr 1 <;> omega

theorem rL (t : Tabs k h) (i : ℕ) (lj : j < N k h) :
    reads D (t.L i j) ↔ D.live i j := by rw [tabL t i (small D lj),rLive]

theorem rTurn (i j l : ℕ) : reads D (turn i j l) ↔ D.T i j l := by
  by_cases a : i < j <;> by_cases b : l < i <;> by_cases c : l < j <;>
    simp only [turn,sort3,a,b,c,ite_true,ite_false,rPos,valG,D.raw_eq,D.raw12,D.raw23]

theorem rCol (c : Bool) (i j l : ℕ) : reads D ((turn i j l).col c) ↔ D.sign c i j l := by
  cases c <;> simp [Lit.col,ContactG.sign,rTurn]

theorem combo {α : Type} {s : List α} {n : ℕ} {a : List α} (ha : a ∈ combs n s) :
    a.length = n ∧ a.Sublist s := by
  induction n, s using combs.induct generalizing a with
  | case1 s =>
    simp [combs] at ha
    subst a; simp
  | case2 n => simp [combs] at ha
  | case3 n i s ih ih' =>
    rw [combs,List.mem_append] at ha
    rcases ha with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨len,sub⟩ := ih hu
      exact ⟨by simp [len],sub.cons_cons _⟩
    obtain ⟨len,sub⟩ := ih' h
    exact ⟨len,sub.cons _⟩

theorem permBound {g : List ℕ} (hg : g ⊆ names k h) (p : (i,j,l) ∈ perms3 g) :
    i < N k h ∧ j < N k h ∧ l < N k h := by
  unfold perms3 at p
  split at p
  next a b c =>
    have la := List.mem_range.mp (hg (by simp : a ∈ [a,b,c]))
    have lb := List.mem_range.mp (hg (by simp : b ∈ [a,b,c]))
    have lc := List.mem_range.mp (hg (by simp : c ∈ [a,b,c]))
    simp at p
    rcases p with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩
  simp at p

theorem turnBlock (t : Tabs k h) (g : List ℕ) (hg : g ∈ combs 3 (names k h)) :
    Good D (bTurn t g) := by
  unfold bTurn
  apply (append D _ _).mpr
  refine ⟨by split <;> simp,?_⟩
  apply (flat D _ _).mpr
  rintro ⟨i,j,l⟩ p
  obtain ⟨_,lj,ll⟩ := permBound (combo hg).2.subset p
  dsimp only
  split
  · exact empty D
  simp only [addGood,hCons,hNil,rNeg,rL D t _ lj,rL D t _ ll,or_false]
  exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b => D.trans i j l a b

end ES7.GProof

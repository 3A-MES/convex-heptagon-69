import ES7.GLive
import ES7.GKept

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j r : ℕ}

theorem coordIn (c : Bool) {x y : ℕ} (u : D.label i j x y) :
    (if c then x else y) + 1 ∈ coords c (allowed k h i j) := by
  exact List.mem_map.mpr ⟨_,inAllowed D u,by cases c <;> rfl⟩

/-- An empty threshold interval can be skipped because the actual rank
belongs to the list used to compute that interval. -/
theorem rAux (c : Bool) (i j n r : ℕ) (pr : 1 ≤ r) (ln : lim c ≤ n+r) :
    reads D (incAux h c i j (coords c (allowed k h i j)) n r) ↔ D.I c i j (r-1) := by
  induction n generalizing r with
  | zero =>
    rw [incAux]
    refine iff_of_false (rF D) (fun u => ?_)
    obtain ⟨x,lx,y,ly,lab⟩ := D.hasLabel i j u.1
    have := (D.rank_iff c i j x y _ lab).mp u
    cases c <;> simp [lim] at ln this <;> omega
  | succ n ih =>
    rw [incAux]
    split
    next all =>
      refine iff_of_false (rF D) (fun u => ?_)
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel i j u.1
      have lo := (D.rank_iff c i j x y _ lab).mp u
      have hi := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D c lab))
      omega
    split
    next all =>
      rw [rLive]
      refine ⟨fun g => ?_,fun u => u.1⟩
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel i j g
      have lo := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D c lab))
      exact (D.rank_iff c i j x y _ lab).mpr (by omega)
    split
    next absent =>
      rw [ih _ (by omega) (by omega),Nat.add_sub_cancel]
      refine ⟨?_,?_⟩
      · intro u
        obtain ⟨x,_,y,_,lab⟩ := D.hasLabel i j u.1
        apply (D.rank_iff c i j x y _ lab).mpr
        have := (D.rank_iff c i j x y _ lab).mp u
        omega
      intro u
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel i j u.1
      have ne : (if c then x else y) + 1 ≠ r := by
        intro eq
        have a := coordIn D c lab
        rw [eq] at a
        simp at absent
        exact absent a
      have lo := (D.rank_iff c i j x y _ lab).mp u
      exact (D.rank_iff c i j x y _ lab).mpr (by omega)
    simp [valG]

theorem tabI (t : Tabs k h) (c : Bool) (li : i < M) (lj : j < M) (lr : r < 8) :
    t.I c i j r = incP k h c i j r := by
  rw [Tabs.I,Memo.get_eq]
  unfold M at li lj
  unfold incKey M
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> congr 1 <;>
    first | omega | (simp only [beq_iff_eq,beq_eq_false_iff_ne]; omega)

theorem rI (t : Tabs k h) (c : Bool) (li : i < N k h) (lj : j < N k h)
    (pr : 1 ≤ r) (lr : r < 8) :
    reads D (t.I c i j r) ↔ D.I c i j (r-1) := by
  rw [tabI t c (small D li) (small D lj) lr,incP]
  exact rAux D c i j _ _ pr (by omega)

def Plain (l : Lit) : Prop := l = F ∨ l.sign = true

theorem plainAux (h : ℕ) (c : Bool) (i j : ℕ) (ps : List ℕ) (n r : ℕ) :
    Plain (incAux h c i j ps n r) := by
  induction n generalizing r with
  | zero => rw [incAux]; exact .inl rfl
  | succ n ih =>
    rw [incAux]
    split
    · exact .inl rfl
    split
    · unfold live; split
      · exact .inl rfl
      exact .inr rfl
    split
    · exact ih _
    exact .inr rfl

theorem plainI (t : Tabs k h) (c : Bool) (i j r : ℕ) : Plain (t.I c i j r) := by
  rw [Tabs.I,Memo.get_eq,incP]
  apply plainAux

theorem bothNormal {x y : Lit} (px : Plain x) (py : Plain y)
    (n : ¬ (x == T || y.isF || y == T || x.isF) = true) :
    reads D (bothL x y) ↔ reads D x ∧ reads D y := by
  simp only [Bool.or_eq_true,not_or, Lit.isF, beq_iff_eq] at n
  have sx := px.resolve_left n.2
  have sy := py.resolve_left n.1.1.2
  obtain ⟨⟨⟨nx,fy⟩,ny⟩,fx⟩ := n
  simp [bothL,Lit.isF,nx,ny,fx,fy,reads,sx,sy,pos,valG]

theorem rBoth {x y : Lit} (px : Plain x) (py : Plain y) :
    reads D (bothL x y) ↔ reads D x ∧ reads D y := by
  by_cases n : (x == T || y.isF || y == T || x.isF) = true
  · simp only [Bool.or_eq_true,Lit.isF,beq_iff_eq] at n
    rcases n with ((rfl | rfl) | rfl) | rfl <;> simp [bothL,Lit.isF,T,F,pos,Lit.neg,reads,valG] <;>
      split_ifs <;> simp_all [T,F,pos,Lit.neg,valG]
  exact bothNormal D px py n

theorem bothBlock {x y : Lit} (px : Plain x) (py : Plain y) : Good D (bothEv x y) := by
  unfold bothEv
  split
  · exact empty D
  simp only [append,decl,addGood,hCons,hNil,rNeg,rBoth D px py]
  tauto

end ES7.GProof

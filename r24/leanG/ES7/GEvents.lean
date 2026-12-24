import GenG
import ES7.GGeometry

/-! Interpretation of symbolic atoms. Rank 1 in the generator is the
base edge (rank 0 in the geometric recursion). -/
noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

def valG : Atom → Prop
  | .tru => True
  | .occupied i => D.used i
  | .count i r => D.count (i+1) r
  | .before i j => D.earlier i j
  | .live i j => D.live i j
  | .turn i j l => D.T i j l
  | .last i => D.lastAt i
  | .incoming c i j r => D.I c i j (r-1)
  | .extended i j r => D.O i j (r-1)
  | .both a b => valG a ∧ valG b
  | .pivot c j r i => D.pivot c j (r-1) i
  | .down j r l => D.down j (r-1) l
  | .four c i j l => D.A c i j l
  | .ends c i l => D.E c i l
  | .five i j l => D.B i j l
  | .six i l => D.C i l

def reads (l : Lit) : Prop := if l.sign then valG D l.atom else ¬ valG D l.atom
def Good (es : List Ev) : Prop := ∀ c, Ev.clause c ∈ es → Holds (valG D) c

@[simp] theorem rPos (a : Atom) : reads D (pos a) ↔ valG D a := by rfl
@[simp] theorem rT : reads D T := by change valG D .tru; exact True.intro
@[simp] theorem rNeg (l : Lit) : reads D l.neg ↔ ¬ reads D l := by
  rcases l with ⟨_ | _,a⟩ <;> simp [reads,Lit.neg]
@[simp] theorem rF : ¬ reads D F := by simp [F]
theorem notF {l : Lit} (hl : reads D l) : l.isF = false := by
  simp only [Lit.isF, beq_eq_false_iff_ne]
  rintro rfl
  exact rF D hl

@[simp] theorem empty : Good D [] := by simp [Good]
@[simp] theorem append (a b : List Ev) : Good D (a ++ b) ↔ Good D a ∧ Good D b := by
  simp only [Good,List.mem_append]
  exact ⟨fun f => ⟨fun c h => f c (.inl h),fun c h => f c (.inr h)⟩,
    fun ⟨l,r⟩ c h => h.elim (l c) (r c)⟩
@[simp] theorem flat {α : Type} (xs : List α) (f : α → List Ev) :
    Good D (xs.flatMap f) ↔ ∀ x ∈ xs, Good D (f x) := by
  constructor
  · exact fun g x hx c hc => g c (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  intro g c hc
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
  exact g x hx c h
@[simp] theorem decl (a : Atom) : Good D [.decl a] := by simp [Good]
@[simp] theorem decls {α : Type} (xs : List α) (f : α → Atom) :
    Good D (xs.map fun x => Ev.decl (f x)) := by simp [Good]
@[simp] theorem branch {p : Prop} [Decidable p] (a b : List Ev) :
    Good D (if p then a else b) ↔ (p → Good D a) ∧ (¬p → Good D b) := by
  by_cases hp : p <;> simp [hp]

theorem addGood (c : Clause) : Good D (add c) ↔ Holds (valG D) c := by
  unfold add
  split
  next h =>
    exact iff_of_true (empty D) ⟨T,List.contains_iff_mem.mp h,rT D⟩
  next =>
    constructor
    · intro g
      obtain ⟨l,hl,v⟩ := g _ (List.mem_singleton_self _)
      exact ⟨l,(List.mem_filter.mp hl).1,v⟩
    rintro ⟨l,hl,v⟩ c' hc
    have eq := Ev.clause.inj (List.mem_singleton.mp hc)
    subst c'
    exact ⟨l,List.mem_filter.mpr ⟨hl,by simp [notF D v]⟩,v⟩

@[simp] theorem hNil : ¬ Holds (valG D) [] := by simp [Holds]
@[simp] theorem hCons (l : Lit) (c : Clause) :
    Holds (valG D) (l::c) ↔ reads D l ∨ Holds (valG D) c := by
  simp [Holds,reads]
theorem hMap {α : Type} (l : List α) (f : α → Lit) :
    Holds (valG D) (l.map f) ↔ ∃ x ∈ l, reads D (f x) := by
  constructor
  · rintro ⟨a,ha,va⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,hx,va⟩
  rintro ⟨x,hx,v⟩
  exact ⟨_,List.mem_map_of_mem hx,v⟩

theorem uptoMem {a b i : ℕ} : i ∈ upto a b ↔ a ≤ i ∧ i < b := by
  simp only [upto,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  exact fun h => ⟨i-a,by omega,by omega⟩

theorem first : Good D [.decl .tru, .clause [T]] := by
  intro c hc
  simp at hc
  subst c
  exact ⟨T,by simp,rT D⟩

end ES7.GProof

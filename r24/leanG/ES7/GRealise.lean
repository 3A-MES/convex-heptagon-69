import ES7.GPacket

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

theorem pairBounds {i j : ℕ} (p : (i,j) ∈ pairs k h) : i < N k h ∧ j < N k h := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp p
  split at m
  next a b =>
    have sub := (combo hxs).2.subset
    have la := List.mem_range.mp (sub (by simp : a ∈ [a,b]))
    have lb := List.mem_range.mp (sub (by simp : b ∈ [a,b]))
    simp at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  simp at m

theorem tripleBounds {t : Tabs k h} {i j l : ℕ} (p : (i,j,l) ∈ triples t) :
    (i < N k h ∧ j < N k h ∧ l < N k h) ∧ isTriple t i j l = true := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp p
  exact ⟨permBound (combo hxs).2.subset (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩

theorem ordersSubset {ok : ℕ → ℕ → Bool} {n : ℕ} {s a : List ℕ}
    (m : a ∈ orders ok n s) : a ⊆ s := by
  induction n, s using orders.induct generalizing a with
  | case1 => simp [orders] at m
  | case2 =>
    rw [orders] at m
    exact (List.mem_singleton.mp m) ▸ List.Subset.refl _
  | case3 n l ne ih =>
    rw [orders] at m <;> try exact ne
    obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp m
    dsimp only at w
    split at w
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp w
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hi
      exact (List.mem_filter.mp ((ih i hp) h)).1
    simp at w

def Checked (fs : List Block) : Prop := ∀ f ∈ fs, Good D (f ())

theorem checkAppend (a b : List Block) : Checked D (a ++ b) ↔ Checked D a ∧ Checked D b := by
  simp [Checked,List.mem_append,or_imp,forall_and]

theorem checkOne (f : Block) : Checked D [f] ↔ Good D (f ()) := by simp [Checked]
theorem checkTwo (a b : Block) :
    Checked D [a,b] ↔ Good D (a ()) ∧ Good D (b ()) := by simp [Checked]

theorem checkMap {α : Type} (s : List α) (f : α → Block) :
    Checked D (s.map f) ↔ ∀ x ∈ s, Good D (f x ()) := by
  constructor
  · exact fun g x hx => g _ (List.mem_map_of_mem hx)
  intro g a ma
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
  exact g x hx

/- All 15 blocks in the original order, for the same valuation. -/
set_option maxHeartbeats 1200000 in
theorem allBlocks : Checked D (blocks k h) := by
  simp only [blocks,checkAppend,checkMap,checkOne,checkTwo]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first D,presentBlock D⟩,?_⟩,turnBlock D _⟩,cupsBlock D⟩,
    lastBlock D _⟩,keptBlock D⟩,?_⟩,witnessBlock D _⟩,?_⟩,?_⟩,?_⟩,fullBlock D⟩,?_⟩,?_⟩
  · intro xs hx
    split
    next i j =>
      have sub := (combo hx).2
      have ord := List.pairwise_lt_range.sublist sub
      simp at ord
      exact liveBlock D ord (List.mem_range.mp (sub.subset (by simp)))
    exact empty D
  · rintro ⟨i,j⟩ m
    exact incBlock D _ (pairBounds m).1 (pairBounds m).2
  · rintro ⟨i,j⟩ m
    exact outBlock D _ (pairBounds m).1 (pairBounds m).2
  · exact fun j m => pivotBlock D _ j (List.mem_range.mp m)
  · rintro ⟨i,j,l⟩ m
    obtain ⟨⟨li,lj,ll⟩,tr⟩ := tripleBounds m
    exact growBlock D _ li lj ll tr
  · rintro ⟨i,j,l⟩ m
    obtain ⟨⟨_,lj,ll⟩,_⟩ := tripleBounds m
    exact pathsBlock D _ lj ll i
  intro xs hx
  rw [flat]
  intro ys hy
  split
  next i j l m =>
    have sub : [i,j,l,m] ⊆ names k h := fun _ h => (combo hx).2.subset (ordersSubset hy h)
    exact packetBlock D _ _ _ i (List.mem_range.mp (sub (by simp)))
      (List.mem_range.mp (sub (by simp))) (List.mem_range.mp (sub (by simp)))
  exact empty D

theorem satisfies : Input k h (valG D) := by
  intro c hc
  obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp hc
  obtain ⟨ev,hev,eq⟩ := List.mem_filterMap.mp mem
  cases ev with
  | decl => cases eq
  | clause c' =>
    have e : c' = c := Option.some.inj eq
    subst c'
    exact allBlocks D f hf c hev

end ES7.GProof

namespace ES7
/-- Uniform in k and h. No refutation or external certificate is used. -/
theorem ContactG.realise {k h : ℕ} (D : ContactG k h) :
    ∃ v : GenG.Atom → Prop, GenG.Input k h v :=
  ⟨GProof.valG D,GProof.satisfies D⟩

end ES7

import Sym
import ES7.Count

/-! Reglas para demostrar que una valoración cumple una fórmula simbólica (`../genM/Sym.lean`).
Es lo de `../leanG/ES7/GEvents.lean`, para cualquier tipo de átomos. -/
namespace Sym
variable {α : Type} (v : α → Prop)

def reads (l : Lit α) : Prop := if l.sign then v l.atom else ¬ v l.atom
def Good (es : List (Ev α)) : Prop := ∀ c, Ev.clause c ∈ es → Holds v c

@[simp] theorem rPos (a : α) : reads v (pos a) ↔ v a := by rfl
@[simp] theorem rNeg (l : Lit α) : reads v l.neg ↔ ¬ reads v l := by
  rcases l with ⟨_ | _,a⟩ <;> simp [reads,Lit.neg]
theorem rCol (l : Lit α) (c : Bool) :
    reads v (l.col c) ↔ if c then reads v l else ¬ reads v l := by
  cases c <;> simp [Lit.col]

@[simp] theorem Good.empty : Good v [] := by simp [Good]
@[simp] theorem Good.append (a b : List (Ev α)) : Good v (a ++ b) ↔ Good v a ∧ Good v b := by
  simp only [Good,List.mem_append]
  exact ⟨fun f => ⟨fun c h => f c (.inl h),fun c h => f c (.inr h)⟩,
    fun ⟨l,r⟩ c h => h.elim (l c) (r c)⟩
@[simp] theorem Good.flat {β : Type} (xs : List β) (f : β → List (Ev α)) :
    Good v (xs.flatMap f) ↔ ∀ x ∈ xs, Good v (f x) := by
  constructor
  · exact fun g x hx c hc => g c (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  intro g c hc
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
  exact g x hx c h
@[simp] theorem Good.decl (a : α) : Good v [Ev.decl a] := by simp [Good]
@[simp] theorem Good.decl2 (a b : α) : Good v [Ev.decl a,Ev.decl b] := by simp [Good]
@[simp] theorem Good.branch {p : Prop} [Decidable p] (a b : List (Ev α)) :
    Good v (if p then a else b) ↔ (p → Good v a) ∧ (¬p → Good v b) := by
  by_cases hp : p <;> simp [hp]

@[simp] theorem hNil : ¬ Holds v ([] : Clause α) := by simp [Holds]
@[simp] theorem hCons (l : Lit α) (c : Clause α) : Holds v (l::c) ↔ reads v l ∨ Holds v c := by
  simp [Holds,reads]

/-- Quitar literales falsos y descartar cláusulas con uno verdadero no cambia nada. -/
theorem Good.filtered [DecidableEq α] {T F : Lit α} (hT : reads v T) (hF : ¬ reads v F)
    (c : Clause α) : Good v (if c.contains T then [] else [.clause (c.filter fun l => !(l == F))]) ↔
      Holds v c := by
  split
  next h => exact iff_of_true (Good.empty v) ⟨T,List.contains_iff_mem.mp h,hT⟩
  next =>
    constructor
    · intro g
      obtain ⟨l,hl,hv⟩ := g _ (List.mem_singleton_self _)
      exact ⟨l,(List.mem_filter.mp hl).1,hv⟩
    rintro ⟨l,hl,hv⟩ c' hc
    have eq := Ev.clause.inj (List.mem_singleton.mp hc)
    subst c'
    refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,hv⟩
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
    rintro rfl
    exact hF hv

theorem Input.of_blocks {bs : List (Block α)} (h : ∀ b ∈ bs, Good v (b ())) : Input bs v := by
  intro c hc
  obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨e,he,ec⟩ := List.mem_filterMap.mp hc
  cases e with
  | decl a => simp at ec
  | clause d =>
    simp only [Option.some.injEq] at ec
    exact h b hb c (ec ▸ he)

theorem combo {β : Type} {s : List β} {n : ℕ} {a : List β} (ha : a ∈ combs n s) :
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

theorem mem_upto {a b i : ℕ} : i ∈ upto a b ↔ a ≤ i ∧ i < b := by
  simp only [upto,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  exact fun h => ⟨i-a,by omega,by omega⟩

/-- Una ordenación compatible solo permuta los nombres, y respeta los órdenes fijos. -/
theorem mem_orders {ok : ℕ → ℕ → Bool} {n : ℕ} {l o : List ℕ} (h : o ∈ orders ok n l) :
    (∀ i ∈ o, i ∈ l) ∧ (l.Nodup → o.Nodup) ∧ o.length ≤ l.length ∧ o.Pairwise (fun i j => ok i j = true) := by
  induction n generalizing l o with
  | zero => simp [orders] at h
  | succ n ih =>
    cases l with
    | nil => simp [orders] at h
    | cons a t =>
    cases t with
    | nil =>
      simp only [orders,List.mem_singleton] at h
      subst h
      simp
    | cons b t =>
      simp only [orders,List.mem_flatMap] at h
      obtain ⟨i,hi,h⟩ := h
      split at h
      next all =>
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨sub,nd,len,pw⟩ := ih hu
        have lt : ((a::b::t).filter (· != i)).length < (a::b::t).length := by
          refine lt_of_le_of_ne (List.length_filter_le _ _) fun e => ?_
          have := List.length_filter_eq_length_iff.mp e i hi
          simp at this
        refine ⟨?_,?_,?_,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi
          exact (List.mem_filter.mp (sub j hj)).1
        · intro d
          refine List.nodup_cons.mpr ⟨fun m => ?_,nd (d.filter _)⟩
          simpa using (List.mem_filter.mp (sub i m)).2
        · rw [List.length_cons]
          omega
        · refine List.pairwise_cons.mpr ⟨fun j hj => ?_,pw⟩
          exact List.all_eq_true.mp all j (sub j hj)
      next => simp at h

end Sym

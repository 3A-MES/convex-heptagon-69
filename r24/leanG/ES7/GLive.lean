import ES7.GOrder

noncomputable section
namespace ES7.GProof
open GenG
variable {k h : ℕ} (D : ContactG k h)

variable {i j x y : ℕ}

def heights (h j : ℕ) :=
  if isCore h j then shape j else if j == e h then [3,3,3,3,3] else [4,4,4,4,4]

theorem dest (lab : D.label i j x y) :
    ∃ a, (a,x+1) ∈ (heights h j).zipIdx 1 ∧ y < a := by
  obtain ⟨lx,ly,low,core,spec,_⟩ := D.valid i j x y lab
  unfold heights
  split
  next hj =>
    have lj : j < 20+h := of_decide_eq_true hj
    obtain ⟨tx,ty⟩ := core (by omega)
    by_cases small : j < 20
    · obtain ⟨xx,yy⟩ := low small
      refine ⟨lowColumn j x,?_,yy⟩
      rw [(show shape j = _ from (shapes ⟨j,small⟩).1)]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.zipIdx_cons]
    refine ⟨3,?_,ty⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [shape,isLow,small,List.zipIdx_cons]
  split
  next ej =>
    have eq := beq_iff_eq.mp ej
    refine ⟨3,?_,spec (by unfold ContactG.special; unfold e at eq; omega)⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp [List.zipIdx_cons]
  refine ⟨4,?_,ly⟩
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp [List.zipIdx_cons]

theorem inDomain (lab : D.label i j x y) :
    (x+1,y+1) ∈ domain k h i j := by
  obtain ⟨a,ha,ya⟩ := dest D lab
  obtain ⟨lx,ly,_,_,_,cap,src,sp,left,right,last⟩ := D.valid i j x y lab
  apply List.mem_flatMap.mpr
  refine ⟨(a,x+1),ha,List.mem_map.mpr ⟨y+1,List.mem_filter.mpr ⟨uptoMem.mpr ⟨by omega,by omega⟩,?_⟩,rfl⟩⟩
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [Bool.and_eq_true,neg,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,isHigh,isCore,isLow,isLeft,isRight,
    leftS,rightS,b,e,Nat.add_sub_cancel]
  unfold ContactG.special at sp
  unfold ContactG.left at left
  unfold ContactG.right at right
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro h
    have := cap (by omega) (by omega)
    omega
  · rintro ⟨li,bad⟩
    obtain ⟨lo,up,ty⟩ := src li
    rw [capExtent h li] at bad
    have tx : x ≤ extent h i true := by
      by_cases xp : 0 < x
      · obtain ⟨x3,col⟩ := up xp
        have := (lowExtent h li (show x-1 < 4 by omega)).mpr ⟨by omega,col⟩
        omega
      omega
    rcases bad with (⟨x4,y0⟩ | b1) | b2
    · by_cases xt : x < 3
      · rw [shEq li xt] at y0
        have := lo xt
        omega
      have ex : x = 3 := by omega
      rw [ex,sh,show shape i = _ from (shapes ⟨i,li⟩).1] at y0
      change y+1 ≤ 0 at y0
      omega
    · omega
    omega
  · intro h
    have := sp (by omega)
    omega
  · rintro ⟨⟨li,lj⟩,bad⟩
    have := left ⟨by have := of_decide_eq_true li.1; omega,by have := of_decide_eq_true li.2; omega⟩
      ⟨by have := of_decide_eq_true lj.1; omega,by have := of_decide_eq_true lj.2; omega⟩
    exact bad ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  · rintro ⟨⟨li,lj⟩,bad⟩
    have := right (by have := of_decide_eq_true li.1; omega) (by have := of_decide_eq_true lj.1; omega)
    exact bad ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  rintro ⟨eq,lt⟩
  have := last (by omega)
  have := of_decide_eq_true lt
  omega

theorem inAllowed (lab : D.label i j x y) :
    (x+1,y+1) ∈ allowed k h i j := by
  have g := lab.1.1
  have ordOk := notF D ((rOrd D g.1 g.2.1 (liveNe D g)).mpr g.2.2)
  simpa [allowed,ordOk] using inDomain D lab

theorem liveOne (li : i < N k h) (lj : j < N k h) (ne : i ≠ j) :
    Good D (bLive1 k h i j) := by
  unfold bLive1
  dsimp only
  split
  · exact empty D
  simp only [append,decl,true_and,addGood,hCons,hNil,or_false,rNeg,rPos,valG,
    presentActive D li,presentActive D lj]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact imp_iff_not_or.mp fun g => g.1
  · exact imp_iff_not_or.mp fun g => g.2.1
  · exact imp_iff_not_or.mp fun g => (rOrd D g.1 g.2.1 ne).mpr g.2.2
  · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b =>
      imp_iff_not_or.mp fun o => ⟨a,b,(rOrd D a b ne).mp o⟩
  split
  next none =>
    simp only [addGood,hCons,hNil,or_false,rNeg,rPos,valG]
    intro g
    obtain ⟨x,_,y,_,lab⟩ := D.hasLabel i j g
    have := inAllowed D lab
    simp [List.isEmpty_iff.mp none] at this
  exact empty D

theorem liveBlock (ij : i < j) (lj : j < N k h) : Good D (bLive k h i j) := by
  have li := ij.trans lj
  unfold bLive
  rw [append,append]
  exact ⟨⟨by split <;> simp,liveOne D li lj ij.ne⟩,liveOne D lj li ij.ne'⟩

end ES7.GProof

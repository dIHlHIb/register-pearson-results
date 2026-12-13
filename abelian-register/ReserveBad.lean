import ReserveJump

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
variable {G : Type} [Group G] {d : G} {b : List (Row G)} {J : Nat}

private local instance : Std.Associative (fun a b : G => a+b) := ⟨Group.add_assoc⟩
private local instance : Std.Commutative (fun a b : G => a+b) := ⟨Group.add_comm⟩

def offsets (p : Bool) (b : List (Row G)) := if p then bases b else 0

theorem prepaid (seed : Nat) (fit : seed≤J) (p : Bool) (limit : ∀ a∈b, p=false → a.r≤223)
    (caps : ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    ∃ j u v, Raw b (mul (-d) j+offsets p b) u v ∧ j+seed≤max seed (b.length+J-2) ∧
      v+total (toll p) b≤u+32*min (j+seed) b.length := by
  induction b with
  | nil => exact ⟨0,0,0,by simp [offsets,bases,mul,zero_add,Raw.nil],by simp; omega,by simp [total]⟩
  | cons a b ih =>
    obtain ⟨j,u,v,raw,top,pay⟩ := ih (fun a h => limit a (by simp [h]))
      (fun a h => caps a (by simp [h]))
    have off : offsets p (a::b)=origin p a+offsets p b := by
      cases p <;> simp [offsets,bases,origin,zero_add]
    rw [off]
    have add : total (toll p) (a::b)=toll p a+total (toll p) b := rfl
    rw [add,List.length_cons]
    rcases alternatives p (limit a (by simp)) (caps a (by simp)) with
      ⟨x,y,hx,hy,eq,cost⟩|⟨zero,small,m,x,y,mp,cap,hx,hy,xy,eq⟩
    · have path := Raw.cons (a:=a) hx hy eq raw
      rw [show origin p a+(mul (-d) j+offsets p b)=
        mul (-d) j+(origin p a+offsets p b) by ac_rfl] at path
      exact ⟨_,_,_,path,by omega,by omega⟩
    rw [zero,zero_add]
    by_cases enough : b.length<j+seed
    · have stay := Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (by decide) (by decide)
        (zero_add _).symm raw
      rw [zero_add] at stay
      exact ⟨_,_,_,stay,by omega,by omega⟩
    have path := Raw.cons (a:=a) (by omega : x≤255) (by omega : y≤255) eq raw
    rw [←add_assoc,←mul_add] at path
    exact ⟨_,_,_,path,by omega,by omega⟩

theorem bad (p : Bool) (limit : ∀ a∈b, p=false → a.r≤223)
    (caps : ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    ∃ j u v, Raw b (mul (-d) j+offsets p b) u v ∧ j≤b.length+J ∧
      v+total (toll p) b≤u+32*min j b.length := by
  obtain ⟨j,u,v,path,bound,c⟩ := prepaid 0 (Nat.zero_le _) p limit caps
  exact ⟨j,u,v,path,by omega,c⟩

theorem normal (b : List (Row G)) : total (toll false) b=31*b.length := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    change 31+total (toll false) b=31*(b.length+1)
    omega

theorem extreme (b : List (Row G)) :
    45*b.length+(if ∃ a∈b, 224≤a.r then 181 else 0)≤total (toll true) b+2*total q b := by
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    simp only [List.exists_mem_cons,List.length_cons]
    change _≤toll true a+total (toll true) b+2*(q a+total q b)
    simp only [toll,if_true]
    by_cases z : 224≤a.r
    · rw [if_pos (show ∃ t∈a::b, 224≤t.r from ⟨a,by simp,z⟩),if_pos z]
      omega
    · rw [if_neg z]
      by_cases w : ∃ t∈a::b, 224≤t.r
      · have rest : ∃ t∈b, 224≤t.r := by
          obtain ⟨t,h,k⟩ := w
          rcases List.mem_cons.mp h with rfl|m
          · contradiction
          exact ⟨_,m,k⟩
        rw [if_pos w]
        rw [if_pos rest] at ih
        omega
      rw [if_neg w]
      omega

theorem chosen (caps : ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i)
    (zero : bases b=0) :
    ∃ j u v, Raw b (mul (-d) j) u v ∧ j≤b.length+J ∧
      (31*b.length+v≤u+32*j ∨ 45*b.length+181+v≤u+32*j+2*total q b) := by
  by_cases ex : ∃ a∈b, 224≤a.r
  · obtain ⟨j,u,v,h,cap,amount⟩ := bad true (by simp) caps
    simp only [offsets,if_true,zero,rightZero] at h
    have t := extreme b
    rw [if_pos ex] at t
    exact ⟨j,u,v,h,cap,Or.inr (by omega)⟩
  have small : ∀ a∈b, false=false → a.r≤223 := by
    intro a ha _
    apply Nat.le_of_not_gt
    intro large
    exact ex ⟨a,ha,large⟩
  obtain ⟨j,u,v,h,cap,amount⟩ := bad false small caps
  simp only [offsets,Bool.false_eq_true,if_false,rightZero] at h
  rw [normal] at amount
  exact ⟨j,u,v,h,cap,Or.inl (by omega)⟩

#print axioms bad
#print axioms chosen
end Slope.Reserve

import PairedRows
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}

variable {p q : List Duo} {i j : Duo}

theorem notDouble (l : a ∣ x) (h : ¬2*a ∣ x) :
    ∃ k : Int, x=a*(2*k+1) := by
  obtain ⟨k,rfl⟩ := l
  refine ⟨k/2,?_⟩
  have odd : k≠2*(k/2) := by
    intro e
    apply h
    refine ⟨k/2,?_⟩
    rw [Int.mul_comm 2 a,Int.mul_assoc,←e]
  rw [show 2*(k/2)+1=k by omega]

theorem carryPair (h : ∃ z : Int, x=a*(2*z+1)) (l : ∃ z : Int, y=a*(2*z+1)) :
    2*a ∣ x+y := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := l
  refine ⟨u+v+1,?_⟩
  rw [←Int.mul_add,Int.mul_comm 2 a,Int.mul_assoc,show 2*u+1+(2*v+1)=2*(u+v+1) by omega]

/-- A power-of-two block of n pairs has displacement exactly 8n modulo 16n. -/
theorem dyadic (h : Better (pack p++t) wide) (len : p.length=2^k) :
    ∃ z : Int, travel p = (2:Int)^(k+3)*(2*z+1) := by
  induction k generalizing p t with
  | zero =>
    have e : p.length=1 := len
    cases p with
    | nil => contradiction
    | cons j l =>
      have u : l=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at e;omega)
      subst l
      have a := (travelSame [j]).avoid (k:=4) h (by rw [packSize];simp) (.inr (by rw [packSize];simp))
      apply notDouble _ a
      simpa [travel] using j.div
  | succ k ih =>
    have large : 1≤2^k := Nat.two_pow_pos k
    have n : p.length=2^k+2^k := by rw [len,Nat.pow_succ,Nat.mul_two]
    let v := p.take (2^k)
    let u := p.drop (2^k)
    have left : v.length=2^k := by simp [v,n]
    have right : u.length=2^k := by simp [u,n]
    have eq : v++u=p := List.take_append_drop _ _
    have hv : Better (pack (v++u)++t) wide := by rwa [eq]
    have sum := carryPair (ih hv.tail left) (ih hv.head right)
    rw [←travelAdd,eq,←Int.pow_succ'] at sum
    apply notDouble sum
    rw [←Int.pow_succ']
    apply (travelSame p).avoid h
    · rw [packSize];omega
    right
    rw [packSize,len,Nat.pow_add (m:=k+1) (n:=4)]
    change 2≤2*2^(k+1) ∧ 8*(2*2^(k+1))≤2^(k+1)*16
    omega

#print axioms dyadic
end RegisterLimit.Readout

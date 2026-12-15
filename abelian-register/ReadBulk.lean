import ReadSharp
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

abbrev Decoder := Int → Bool → Int
def Fits (s : List Row) (d : Decoder) (D : Nat) :=
  ∀ x z b, Run s x z b →
    -(D:Int)≤x-d (z%1024) b ∧ x-d (z%1024) b≤D

theorem join (p : Run s x z b) (q : Run t y w c) :
    Run (s++t) (x+y) (z+w) (xor b c) := by
  induction p with
  | nil => simpa using q
  | cons i hi _ ih =>
    rw [List.cons_append,Int.add_assoc,Int.add_assoc,Bool.xor_assoc]
    exact .cons i hi ih

/-- A low and a high input in the same cell.  Entries away from these
    witnesses are unrestricted.  Each row has its own origin. -/
def Pin (f : Row) (a : Int) :=
  ∃ i j : Nat, ∃ k l : Int, i≤255 ∧ j≤255 ∧ (i:Int)≤51*a ∧ 51*(1+a)≤(j:Int)+(4-a+3)/4 ∧
    f.m i=f.m 0+a+1024*k ∧ f.m j=f.m 0+a+1024*l ∧
    f.bit i=f.bit 0 ∧ f.bit j=f.bit 0

def Ends (f : Row) := Pin f 0 ∧ Pin f 4
def Five (f : Row) := ∀ a, 0≤a → a≤4 → Pin f a
def Cover (s : List Row) (n : Int) :=
  ∃ z b, ∀ a, 0≤a → a≤4*n → ∃ i j k l : Int,
    Run s i (z+a+1024*k) b ∧ Run s j (z+a+1024*l) b ∧
    i≤51*a ∧ 51*(n+a)≤j+(4*n-a+3)/4

theorem fiveCover (p : Five f) : Cover [f] 1 := by
  refine ⟨f.m 0,f.bit 0,?_⟩
  intro a u v
  obtain ⟨i,j,k,l,hi,hj,m,n,c,d,r,t⟩ := p a u v
  have x := Run.cons (f:=f) i hi .nil
  have y := Run.cons (f:=f) j hj .nil
  simp only [Int.add_zero,Bool.xor_false,c,d,r,t] at x y
  exact ⟨_,_,k,l,x,y,m,n⟩

theorem extendCover {n : Int} (p : Cover t n) (q : Ends f) (pos : 1≤n) :
    Cover (f::t) (n+1) := by
  obtain ⟨z,b,h⟩ := p
  refine ⟨f.m 0+z,xor (f.bit 0) b,?_⟩
  intro a u v
  let c := if a≥4 then (4:Int) else 0
  have r : Pin f c ∧ 0≤a-c ∧ a-c≤4*n ∧ (c=0 ∨ c=4) := by
    unfold c;split
    · exact ⟨q.2,by omega,by omega,.inr rfl⟩
    exact ⟨q.1,by omega,by omega,.inl rfl⟩
  obtain ⟨pin,U,V,C⟩ := r
  obtain ⟨i,j,k,l,hi,hj,m,o,d,e,g,h'⟩ := pin
  obtain ⟨x,y,K,L,s,t,w,r⟩ := h (a-c) U V
  have left := Run.cons (f:=f) i hi s
  have right := Run.cons (f:=f) j hj t
  rw [g,show f.m i+(z+(a-c)+1024*K)=f.m 0+z+a+1024*(k+K) by omega] at left
  rw [h',show f.m j+(z+(a-c)+1024*L)=f.m 0+z+a+1024*(l+L) by omega] at right
  refine ⟨_,_,_,_,left,right,by omega,?_⟩
  omega

theorem pinCover (p : ∀ g∈s, Ends g) (q : Five f) :
    Cover (s++[f]) (s.length+1 : Int) := by
  induction s with
  | nil => simpa using fiveCover q
  | cons g s ih =>
    rw [List.cons_append,List.length_cons,Int.natCast_add,Int.natCast_one]
    exact extendCover (ih (fun g h => p g (by simp [h]))) (p g (by simp)) (by omega)

theorem shortFive : Five short := by
  intro a u v
  let i := (51*a).toNat
  let j := (51*(a+1)-(if a=4 then 0 else 1)).toNat
  refine ⟨i,j,0,0,?_⟩
  simp [i,j,short]
  split <;> omega
#print axioms pinCover
#print axioms shortFive
end RegisterLimit.Readout

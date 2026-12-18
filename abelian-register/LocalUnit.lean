import LocalAtom
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


theorem commonAtom (h : Aligned s wide) : ∃ d b, d%2=1 ∧ Large s 11 (Atom d b) := by
  obtain ⟨r,b,o,t,e,l,w⟩ := manyLow h.toBetter
  cases t with
  | nil => contradiction
  | cons f t =>
    obtain ⟨z,j,q⟩ := w f (by simp)
    let A (i : Nat) := Atom (z+8*((i:Int)-2)) b
    have v : Large s 54 (fun g => ∃ i, i<5 ∧ A i g) := by
      refine ⟨t,e.pop,by simp at l;omega,?_⟩
      intro g m
      obtain ⟨d,k,p⟩ := w g (by simp [m])
      have u : Delta [f,g] (z+-d) false := by simpa using j.delta.add k.rev.delta
      have a := u.small h (e.pair m) (by simp) (by omega)
      change -4*(2:Int)-10≤_ ∧ _≤4*(2:Int)+10 at a
      let i := (center10 (d-z)/8+2).toNat
      have i1 : i<5 := by unfold i;unfold center10 at *;omega
      have i2 : d%1024=(z+8*((i:Int)-2))%1024 := by unfold i;unfold center10 at *;omega
      obtain ⟨x,y,U,V,R,C⟩ := k
      exact ⟨i,i1,x,y,U,V,R.trans i2,C⟩
    obtain ⟨i,_,p⟩ := chooseClass (A:=A) (m:=11) v (by decide)
    exact ⟨z+8*((i:Int)-2),b,by omega,p⟩

theorem repeatAtom (h : ∀ f∈s, Atom d b f) :
    Delta s ((s.length:Int)*d) (if s.length%2=0 then false else b) := by
  induction s with
  | nil => exact ⟨_,_,_,_,_,_,.nil,.nil,by simp,rfl⟩
  | cons f s ih =>
    have p := (h f (by simp)).delta.add (ih (fun g m => h g (by simp [m])))
    have bit : xor b (if s.length%2=0 then false else b) =
        (if (s.length+1)%2=0 then false else b) := by
      split <;> split <;> first | omega | simp
    rw [bit] at p
    rw [List.length_cons,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul,Int.add_comm]
    exact p

theorem shortAtom (h : Aligned s wide) :
    ∃ d b q, d%2=1 ∧ -5≤q ∧ q≤5 ∧ q%128=d%128 ∧ Large s 11 (Atom d b) := by
  obtain ⟨d,b,o,m⟩ := commonAtom h
  obtain ⟨t,w,l,u⟩ := m.reduce (k:=8) (by decide) (fun _ l => l)
  have q := repeatAtom u
  rw [l] at q
  have v := Delta.small (d:=8*d) q h w (by omega) ⟨d,rfl⟩
  rw [l] at v
  refine ⟨d,b,center10 (8*d)/8,o,?_,?_,?_,m⟩ <;> unfold center10 at * <;> omega


#print axioms shortAtom
end RegisterLimit.Readout

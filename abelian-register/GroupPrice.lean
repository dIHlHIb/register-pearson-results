import GroupReach
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}
attribute [local instance] laneGroup dualGroup
variable {F A B : V (Dual J)}


variable {P : Nat}

/-- A block can trade off genuine input separation against filtration depth. -/
def Ticket (J w P : Nat) (s : List Row) (r : Int) :=
  ∀ ⦃L d F⦄, Paid (main J) (side J) w L d F → F 0=true →
    ∃ i : Nat, ∃ A, Reach s (r-(P:Int)*i) F A ∧
      Paid (main J) (side J) w L (d+(i:Nat)) A ∧ A 0=true

theorem Ticket.add (x : Ticket J w P s r) (y : Ticket J w P t q) :
    Ticket J w P (s++t) (r+q) := by
  intro L d F p pos
  obtain ⟨i,B,u,a,c⟩ := y p pos
  obtain ⟨j,A,v,b,e⟩ := x a c
  refine ⟨i+j,A,(v.join u).down ?_,by rwa [←Nat.add_assoc],e⟩
  rw [Int.natCast_add,Int.mul_add];omega

theorem Ticket.ofApprox {s : List Row}
    (estimate : ∀ {L d F}, Paid (main J) (side J) w L d F → ∀ i : Nat, ∃ A,
      Reach s (r-(P:Int)*i) F A ∧ Paid (main J) (side J) w L (d+(i+1)) (plusV F A)) :
    Ticket J w P s r := by
  intro L d F p pos
  let R (i : Nat) := ∃ A, Reach s (r-(P:Int)*i) F A ∧
    Paid (main J) (side J) w L (d+(i+1)) (plusV F A) ∧ A 0=true
  have top : R L := by
    obtain ⟨A,l,u⟩ := estimate p L
    refine ⟨A,l,u,?_⟩
    have z : plusV F A=nilV := u.1 0 (by omega)
    rwa [←eqV z]
  obtain ⟨i,⟨A,l,u,a⟩,best⟩ := RegisterLower.least R L top
  cases i with
  | zero =>
    have t := p.plus (u.weaken (show d≤d+(0+1) by omega))
    rw [←vassoc,cancelV,nv] at t
    exact ⟨0,A,l,t,a⟩
  | succ i =>
    obtain ⟨B,b,q⟩ := estimate p i
    have v := (u.weaken (show d+(i+1)≤d+(i+1+1) by omega)).plus q
    rw [vshuffle,cancelV,nv] at v
    have no : B 0=false := Bool.eq_false_iff.mpr (fun x => by
      have := best i ⟨B,b,q,x⟩;omega)
    refine ⟨i+1,plusV A B,l.add (b.down ?_),v,by simp [plusV,a,no]⟩
    rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega

theorem baseTicket {C : Nat} (s : List Row) (u : ∀ i, C≤gapAt 255 w i+P*i) :
    Ticket J w P s ((C:Int)*s.length) :=
  Ticket.ofApprox (fun p => blockApprox u p s)

def origin (x : (Dual J)) : Bool := decide (x=0)

theorem initPaid (w : Nat) : Paid (main J) (side J) w (2^J-1+w) 0 origin := by
  have z : mul (main J) (2^J)=0 := by
    rw [main,prodMul]
    exact Prod.ext ((cyclicExp _).2.1 _ ) (timesZero _)
  have pos := Nat.two_pow_pos J
  exact ⟨fun _ u => kill (annihilate z _) (by omega),
    fun _ u => kill (annihilate z _) (by omega)⟩

theorem Ticket.bound {D : Nat} {dec : Decoder} (u : Ticket J w P s r)
    (ok : Window ((2^J:Nat):Int) s dec D) : r≤(D:Int)+P*((((2^J:Nat):Int)-1)+w) := by
  obtain ⟨i,A,a,k,e⟩ := u (initPaid w) (by rfl)
  obtain ⟨x,y,c,v,b,f,X,Y,h,t⟩ := a _ e
  rw [zero_add] at t
  have eq : delta (entry J c b) (entry J v f)=0 := of_decide_eq_true t
  rw [delta_eq,zero_add] at eq
  have bit : b=f := by
    have l := congrArg Prod.snd eq
    cases b <;> cases f <;> simp [entry] at l ⊢
  subst f
  have z := congrArg (fun a : (Dual J) => a.1.val) eq
  change (c%((2^J:Nat):Int)).toNat=(v%((2^J:Nat):Int)).toNat at z
  have pos := Nat.two_pow_pos J
  have ne : ((2^J:Nat):Int)≠0 := by omega
  have := Int.emod_nonneg c ne
  have := Int.emod_nonneg v ne
  have m := ok _ _ _ X
  have n := ok _ _ _ Y
  rw [show v%((2^J:Nat):Int)=c%((2^J:Nat):Int) by omega] at n
  have le := k.stop e
  have p : (P:Int)*i≤(P:Int)*(((2^J:Nat):Int)-1+(w:Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

#print axioms Ticket.ofApprox
#print axioms Ticket.bound
end RegisterLimit.Weighted

import TraceEncode
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

def steps (p : Curve) (w : Nat → Nat) (D : Nat) : Nat → List Channel
  | 0 => []
  | j+1 => amplify 4 (steps p w D j) ++
      encode (2^j) (4*w j) D (band (4^j) p) (offset j)

def bill (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 4*bill w j+2^j*(2*(4*w j))

theorem four (j : Nat) : (2:Nat)^j*2^j=4^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_succ,←ih,show (4:Nat)=2*2 by decide]
    ac_rfl

theorem highPass (p : Curve) (w : Nat → Nat) (D J : Nat)
    (mod : ∀ i, i<J → Modulus (4^i) p (w i))
    (room : ∀ i, i<J → 2*(4*w i)<2^D) :
    let cs := steps p w D J
    safe cs ∧ cs.length=J*D ∧ debt cs=bill w J ∧
    ∀ i, predict cs i=2*layers p i J := by
  induction J with
  | zero => simp [steps,safe,debt,bill,predict,layers]
  | succ j ih =>
    obtain ⟨h,l,u,t⟩ := ih (fun i hi => mod i (by omega)) (fun i hi => room i (by omega))
    obtain ⟨a,b,c,d⟩ := times _ 4 h
    obtain ⟨e,f,g,k⟩ := boxEncoding (2^j) (4*w j) D (band (4^j) p) (offset j)
      (by intro i;simpa using bandBound p (w j) _ (mod j (by omega)) i) (room j (by omega))
    obtain ⟨safe',sum,val⟩ := combine _ _ a e
    rw [steps]
    refine ⟨safe',?_,?_,?_⟩
    · rw [List.length_append,b,l,f,Nat.succ_mul]
    · rw [sum,c,g,u,bill]
    · intro i
      rw [val,d,k,t,layers,four]
      omega

def plan (p : Curve) (w : Nat → Nat) (D J : Nat) :=
  steps p w D J ++ encode (2^J) (w J) D p (offset J)

def charge (w : Nat → Nat) (J : Nat) := bill w J+2^J*(2*w J)

theorem exactPlan (p : Curve) (w : Nat → Nat) (D J : Nat)
    (mod : ∀ i, i<J → Modulus (4^i) p (w i))
    (room : ∀ i, i≤J → 2*(4*w i)<2^D)
    (top : ∀ i, -(w J:Int)≤p i ∧ p i≤w J) :
    let cs := plan p w D J
    safe cs ∧ cs.length=(J+1)*D ∧ debt cs=charge w J ∧
    ∀ i, predict cs i=2*((4:Int)^J*p i) := by
  obtain ⟨a,b,c,d⟩ := highPass p w D J mod (fun i h => room i (by omega))
  obtain ⟨e,f,g,k⟩ := boxEncoding (2^J) (w J) D p (offset J) top
    (by have := room J (by omega);omega)
  obtain ⟨safe',sum,val⟩ := combine _ _ a e
  unfold plan
  refine ⟨safe',?_,?_,?_⟩
  · rw [List.length_append,b,f,Nat.succ_mul]
  · rw [sum,c,g,charge]
  · intro i
    rw [val,d,k,four,←Int.mul_add,recover]

def seminorm (w : Nat → Nat) : Nat → Nat
  | 0 => w 0
  | j+1 => 2*seminorm w j+w (j+1)

theorem price (w : Nat → Nat) (J : Nat) :
    charge w J=2*2^J*seminorm w J := by
  induction J with
  | zero => simp [charge,bill,seminorm,Nat.mul_comm]
  | succ j ih =>
    unfold charge at ih ⊢
    rw [bill,Nat.pow_succ,seminorm,Nat.mul_add (2*_),←Nat.mul_assoc (2*_),
      show 2*(2^j*2)*2=4*(2*2^j) by rw [show (4:Nat)=2*2 by decide];ac_rfl,
      Nat.mul_assoc 4,←ih,Nat.mul_add 4]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem more (z : Seq) (J : Nat) :
    weigh (J+1) z=2*weigh J z+z (J+1) := by
  induction J generalizing z with
  | zero => simp [weigh]
  | succ j ih =>
    rw [weigh,ih,show weigh (j+1) z=2^(j+1)*z 0+weigh j (fun i => z (i+1)) by rfl,Int.pow_succ _ (j+1),Int.mul_comm _ 2,Int.mul_assoc 2]
    omega

theorem bridge (w : Nat → Nat) (J : Nat) :
    (seminorm w J:Int)=weigh J (fun i => w i) := by
  induction J with
  | zero => rfl
  | succ j ih => rw [more,seminorm,Int.natCast_add,Int.natCast_mul,ih];rfl

#print axioms bridge
#print axioms four
#print axioms highPass
#print axioms exactPlan
#print axioms price
end TripleSearch.Trace

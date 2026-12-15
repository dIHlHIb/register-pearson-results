import TraceAssembly
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

structure Channel where
  r : Nat
  a : Nat
  b : Seq

def Channel.w (c : Channel) := c.r*c.a
def Channel.read (c : Channel) (i : Nat) :=
  (c.a:Int)*total (c.r*c.r) (fun j => 2*c.b (i+j)-1)

def debt (cs : List Channel) := (cs.map Channel.w).sum
def predict (cs : List Channel) (i : Nat) := (cs.map (fun c => c.read i)).sum
def safe (cs : List Channel) := ∀ c ∈ cs, binary c.b

theorem combine (cs ds : List Channel) (c : safe cs) (d : safe ds) :
    safe (cs++ds) ∧ debt (cs++ds)=debt cs+debt ds ∧
    ∀ i, predict (cs++ds) i=predict cs i+predict ds i := by
  constructor
  · intro a h
    rcases List.mem_append.mp h with h|h
    · exact c a h
    exact d a h
  have natJoin (x y : List Nat) : (x++y).sum=x.sum+y.sum := by
    induction x with
    | nil => simp
    | cons z x ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]
  have intJoin (x y : List Int) : (x++y).sum=x.sum+y.sum := by
    induction x with
    | nil => simp
    | cons z x ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]
  simp [debt,predict,natJoin,intJoin]

def amplify (f : Nat) (cs : List Channel) : List Channel :=
  cs.map (fun c => ⟨c.r,f*c.a,c.b⟩)

theorem times (cs : List Channel) (f : Nat) (good : safe cs) :
    safe (amplify f cs) ∧ (amplify f cs).length=cs.length ∧
    debt (amplify f cs)=f*debt cs ∧
    ∀ i, predict (amplify f cs) i=(f:Int)*predict cs i := by
  refine ⟨?_,by simp [amplify],?_⟩
  · intro a h
    obtain ⟨c,hc,e⟩ := List.mem_map.mp h
    subst a; exact good c hc
  clear good
  induction cs with
  | nil => simp [amplify,debt,predict]
  | cons c cs ih =>
    have eq : amplify f (c::cs)=⟨c.r,f*c.a,c.b⟩::amplify f cs := rfl
    rw [eq]
    obtain ⟨h,u⟩ := ih
    unfold debt at h
    unfold predict at u
    simp only [Channel.read] at u
    simp only [debt,predict,List.map_cons,List.sum_cons,h,u,Nat.mul_add,Int.mul_add,
      Channel.w,Channel.read,Int.natCast_mul,Int.mul_assoc,Nat.mul_left_comm c.r f]
    exact ⟨trivial,fun _ => trivial⟩

def channels (r : Nat) (bs : List (Nat × Seq)) : List Channel :=
  bs.map (fun b => ⟨r,b.1,b.2⟩)

theorem account (r : Nat) (bs : List (Nat × Seq)) :
    debt (channels r bs)=r*(bs.map Prod.fst).sum ∧
    ∀ i, predict (channels r bs) i=total (r*r) (fun j => signedSum bs (i+j)) := by
  constructor
  · induction bs with
    | nil => simp [debt,channels]
    | cons b bs ih =>
      rw [show channels r (b::bs)=⟨r,b.1,b.2⟩::channels r bs by rfl]
      unfold debt at *
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_add]
      rfl
  intro i
  rw [channelSum]
  simp only [predict,channels,List.map_map,Function.comp_def,Channel.read]

def encode (r M D : Nat) (f : Curve) (t : Int) :=
  channels r (digits (2*M) (fun i => (f (i-t)+M).toNat) D)

theorem boxEncoding (r M D : Nat) (f : Curve) (t : Int)
    (range : ∀ i, -(M:Int)≤f i ∧ f i≤M) (room : 2*M<2^D) :
    let cs := encode r M D f t
    safe cs ∧ cs.length=D ∧ debt cs=r*(2*M) ∧
    ∀ i, predict cs i=2*box (r*r) f ((i:Int)-t) := by
  let q : Nat → Nat := fun i => (f (i-t)+M).toNat
  have each (i : Nat) : q i≤2*M := by unfold q;have := range (i-t);omega
  obtain ⟨l,w,b,y⟩ := expand _ q D each room
  obtain ⟨s,u⟩ := account r (digits (2*M) q D)
  rw [w] at s
  refine ⟨?_,?_,s,?_⟩
  · intro a h
    obtain ⟨c,hc,e⟩ := List.mem_map.mp h
    subst a;exact b c hc
  · simp only [encode,channels,List.length_map];exact l
  · intro i
    change predict (channels r (digits (2*M) q D)) i=_
    rw [u,box,←PatternBound.left]
    apply congrSum
    intro j _
    rw [y]
    unfold q
    rw [show ((i+j:Nat):Int)-t=(i:Int)-t+j by omega]
    have := range ((i:Int)-t+j)
    omega

#print axioms combine
#print axioms times
#print axioms account
#print axioms boxEncoding
end TripleSearch.Trace

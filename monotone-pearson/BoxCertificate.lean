import BoxPackets
import GridGate
/-! A per-query path certificate. The cells may use different hash multipliers.
    The surplus list records every spurious route hit, including unused hits
    (zero signed correction). A path needs no distributional assumption. -/
namespace BoxCertificate

structure Hit where
  value : Int
  weight : Nat
  price : value.natAbs ≤ 5*weight

def weight (l : List Hit) := (l.map Hit.weight).sum
def value (l : List Hit) := (l.map Hit.value).sum

theorem surplus (l : List Hit) : (value l).natAbs≤5*weight l := by
  induction l with
  | nil => simp [weight,value]
  | cons x l ih =>
    change (x.value+value l).natAbs≤5*(x.weight+weight l)
    rw [Nat.mul_add]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add x.price ih)

structure Row where
  total : Nat
  part : Nat
  signed : Int

structure State where
  lo : Nat
  hi : Nat
  readout : Int
  spent : Nat

def Invariant (s : State) (m : Nat) (a : Int) :=
  s.lo≤m ∧ m≤s.hi ∧ (a-s.readout).natAbs≤s.spent

def delta (s : State) (r : Row) := r.total-s.lo

def update (s : State) (r : Row) : State :=
  ⟨r.part-delta s r,r.part,s.readout+r.signed,s.spent+5*delta s r⟩

/-- The signed hash pollution may have either sign. The child is an arbitrary
    subset of routes, so it can use less than the full surplus. -/
structure Covers (r : Row) (m child : Nat) (change : Int) : Prop where
  extra : ∃ l : List Hit, r.total=m+weight l ∧ r.signed=change+value l ∧
    child≤r.part ∧ r.part≤child+weight l

theorem step {s : State} {m child : Nat} {a z : Int} {r : Row}
    (old : Invariant s m a) (cover : Covers r m child z) :
    Invariant (update s r) child (a+z) ∧
    (update s r).hi-(update s r).lo≤delta s r := by
  obtain ⟨low,_,acc⟩ := old
  obtain ⟨l,w,c,h,t⟩ := cover.extra
  have pay := surplus l
  simp only [Invariant,update,delta]
  omega

/-- A path of accepted measurements at accuracy unit u. -/
inductive Path (u start : Nat) : Nat → State → Nat → Int → Prop
  | root : Path u start 0 ⟨start,start,0,0⟩ start 0
  | more {n s m a child z r} :
      Path u start n s m a → Covers r m child z →
      delta s r ≤ (n+1)*u →
      Path u start (n+1) (update s r) child (a+z)

theorem path {u start n m : Nat} {s : State} {a : Int}
    (ok : Path u start n s m a) :
    Invariant s m a ∧ s.hi-s.lo≤n*u ∧ s.spent≤5*(n*n*u) := by
  induction ok with
  | root => simp [Invariant]
  | @more n s m a child z r prev cv accept ih =>
    obtain ⟨good,span⟩ := step ih.1 cv
    refine ⟨good,by omega,?_⟩
    have paid := ih.2.2
    simp only [update,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at accept ⊢
    omega

theorem nextTrial {u start n m : Nat} {s : State} {a : Int} {r : Row}
    (ok : Path u start n s m a) (noise : r.total≤m+u) :
    delta s r≤(n+1)*u := by
  obtain ⟨⟨_,h,_⟩,span,_⟩ := path ok
  rw [Nat.add_mul,Nat.one_mul]
  unfold delta
  omega

theorem leaf {u start n m D packet tail : Nat} {s : State} {a dot : Int}
    (ok : Path u start n s m a)
    (model : (dot-a).natAbs≤packet+tail)
    (budget : 32*(n*n*u)≤D) (cost : 2*packet≤D)
    (stop : tail=0 ∨ (tail≤5*m ∧ 20*s.hi≤D)) :
    (dot-s.readout).natAbs≤D := by
  obtain ⟨⟨_,hi,acc⟩,_,spent⟩ := path ok
  omega

/-- Sum all scale pairs, permitting a deterministic bound for omitted text. -/
abbrev Term := Int × Int × Nat

def exactDot (l : List Term) := (l.map Prod.fst).sum
def estimate (l : List Term) := (l.map (fun t => t.2.1)).sum
def radius (l : List Term) := (l.map (fun t => t.2.2)).sum

theorem combine (l : List Term)
    (ok : ∀ t∈l, (t.1-t.2.1).natAbs≤t.2.2) :
    (exactDot l-estimate l).natAbs≤radius l := by
  induction l with
  | nil => simp [exactDot,estimate]
  | cons t l ih =>
    have := ih (fun v hv => ok v (by simp [hv]))
    have := ok t (by simp)
    change (t.1+exactDot l-(t.2.1+estimate l)).natAbs≤t.2.2+radius l
    omega

open MarginGap

/-- With centered integer template the numerator is W times the dot.
    Acceptance at both endpoints certifies the original strict decision. -/
theorem decision (l : List Term) (W : Nat) (X Y p q : Int)
    (ok : ∀ t∈l, (t.1-t.2.1).natAbs≤t.2.2)
    (agree : test p q (X*Y) (6*((W:Int)*estimate l-((W*radius l:Nat):Int))) =
             test p q (X*Y) (6*((W:Int)*estimate l+((W*radius l:Nat):Int)))) :
    test p q (X*Y) (6*((W:Int)*estimate l-((W*radius l:Nat):Int))) =
      test p q (X*Y) (6*((W:Int)*exactDot l)) := by
  have approx : ((1:Nat)*(W*exactDot l: Int)-W*estimate l).natAbs≤W*radius l := by
    simp only [Int.natCast_one,Int.one_mul,←Int.mul_sub,Int.natAbs_mul]
    exact Nat.mul_le_mul_left W (combine l ok)
  have := GridGate.confidence (S:=1) (W:=W) (E:=radius l) (x:=X) (y:=Y)
    (p:=p) (q:=q) (by decide) approx (by simpa using agree)
  simpa using this

#print axioms surplus
#print axioms step
#print axioms path
#print axioms nextTrial
#print axioms leaf
#print axioms combine
#print axioms decision
end BoxCertificate

import JointMessage
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def plus (s : Seq) : Seq := fun j => if s j=1 then 1 else 0
def minus (s : Seq) : Seq := fun j => if s j= -1 then 1 else 0

theorem bitFields (s : Seq) (ok : ∀ j, s j=0 ∨ s j=1 ∨ s j= -1) :
    binary (plus s) ∧ binary (minus s) ∧ ∀ j, plus s j-minus s j=s j := by
  refine ⟨fun i => by unfold plus;split <;> omega,fun i => by unfold minus;split <;> omega,?_⟩
  intro j
  rcases ok j with e|e|e <;> simp [plus,minus,e]

theorem readPair (n i : Nat) (s y : Seq) (ok : ∀ j, s j=0 ∨ s j=1 ∨ s j= -1) :
    product (plus s) y n i+product (minus s) (fun j => -y j) n i=product s y n i := by
  unfold product
  rw [←Carrier.add]
  apply congrSum;intro j _
  rw [←(bitFields s ok).2.2 (i+j),Int.mul_sub,Int.neg_mul];omega

theorem readAll (a b y : Seq) (n p i : Nat) (pos : 0<p)
    (ha : Trains.signs a n) (hb : Trains.signs b n)
    (pair : ∀ i, 0<i → Trains.corr a n i+Trains.corr b n i=0)
    (l : List Hit) :
    (l.map (output n p i a y)).sum + (l.map (output n p i b y)).sum =
    2*n*(l.map (ideal p i y)).sum := by
  induction l with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add]
    have := one a b y n p i pos ha hb pair h
    omega

def cycleScore (x y : Seq) (m i : Nat) :=
  product (plus x) y m i + product (minus x) (fun j => -y j) m i

/-- The train signs and template can be fixed before specifying any
sparse message. The identity is simultaneous at all displacements. -/
theorem common (j p : Nat) (pos : 0<p) (y : Seq) :
    let n := (2:Nat)^j
    ∃ a b, Trains.signs a n ∧ Trains.signs b n ∧
      ∀ l, Sparse (n*p) l → AllowedBits p l →
      let X := packed p a l
      let Z := packed p b l
      binary (plus X) ∧ binary (minus X) ∧ binary (plus Z) ∧ binary (minus Z) ∧
      ∀ i, cycleScore X (Trains.expand p a y) (n*p) i+
        cycleScore Z (Trains.expand p b y) (n*p) i =
        2*n*(l.map (ideal p i y)).sum := by
  intro n
  obtain ⟨a,b,ha,hb,h⟩ := Trains.golay j
  refine ⟨a,b,ha,hb,?_⟩
  intro l sep ok X Z
  have g := ternary n p a l pos ha sep ok
  have t := ternary n p b l pos hb sep ok
  obtain ⟨u,v,_⟩ := bitFields X g
  obtain ⟨c,d,_⟩ := bitFields Z t
  refine ⟨u,v,c,d,?_⟩
  intro i
  rw [cycleScore,cycleScore,readPair _ _ _ _ g,readPair _ _ _ _ t,
      read n p i a,read n p i b]
  exact readAll _ _ _ _ _ _ pos ha hb h _

#print axioms bitFields
#print axioms readPair
#print axioms readAll
#print axioms common
end TripleSearch.Joint

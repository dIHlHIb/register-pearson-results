import Std
namespace TripleSearch

/-- U, V, T represent 1, p, p² with a common denominator. -/
structure Moments where
  U : Int
  V : Int
  T : Int
  bonus : Int

def dot (m : Moments) (x y u v : Int) :=
  m.U*(x*u) + m.V*(x*v+y*u) + m.T*(y*v)

def bit (b : Bool) : Int := b.toNat

def cap (m : Moments) (a b c d : Bool) :=
  (12*m.U-12*m.V+3*m.T+m.bonus) + (12*m.V-m.T-m.bonus)*(bit (a != b)-bit (c != d))

def sqSum (m : Moments) (a b c d : Bool) :=
  let f := bit c-bit a
  let g := bit d-bit b
  dot m f g f g

structure Cube where
  A : Int
  B : Int
  C : Int
  D : Int

def Cube.atL (u : Cube) (l : Int) :=
  ((u.A*l+u.B)*l+u.C)*l+u.D

/-- For l ≥ 2 the energy deficit times 6l(l²−1), with the slope
oriented nonnegative and all free interior bits set to zero. -/
def deficit (m : Moments) (a b c d : Bool) : Cube :=
  let f := bit a+bit c
  let g := bit b+bit d
  let h := f+2*bit b
  let k := g+2*bit c
  let Z := cap m a b c d
  let S := sqSum m a b c d
  ⟨Z,-6*S-18*dot m f g f g, -Z+36*dot m f g h k,6*S-18*dot m h k h k⟩

def Cube.valid (u : Cube) : Prop :=
  0≤u.atL 2 ∧ 0≤u.atL 3 ∧ 0≤u.atL 4 ∧ 0≤u.atL 5 ∧
  0≤u.atL 6 ∧ 0≤u.atL 7 ∧ 0≤u.atL 8 ∧
  0≤192*u.A+16*u.B+u.C ∧ 0≤24*u.A+u.B ∧ 0≤u.A

instance (u : Cube) : Decidable u.valid := by unfold Cube.valid; infer_instance

def endpoint (p : Int) : Moments := ⟨1300000,13*p,164*p-3800000,0⟩

def verify (m : Moments) : Prop :=
  ∀ a b c d : Bool, (deficit m a b c d).valid ∧
    (b=c → 6*sqSum m a b c d≤cap m a b c d)

instance (m : Moments) : Decidable (verify m) := by unfold verify; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem vertices : verify (endpoint 23612) ∧ verify (endpoint 23613) := by decide

def rounded : Moments := ⟨1000000000000,236127000000,55755960129,119613⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem roundedOK : verify rounded := by decide

#print axioms vertices
#print axioms roundedOK
theorem Cube.nonneg {u : Cube} (ok : u.valid) {l : Int} (hl : 2≤l) :
    0≤u.atL l := by
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,c,b,a⟩ := ok
  by_cases x : l≤7
  · have : l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨j,pos,rfl⟩ : ∃ j, 0≤j ∧ l=8+j := ⟨l-8,by omega,by omega⟩
  have ha := Int.mul_nonneg a pos
  have hb := Int.mul_nonneg (Int.add_nonneg ha b) pos
  have hc := Int.mul_nonneg (Int.add_nonneg hb c) pos
  have t := Int.add_nonneg hc h8
  simp only [atL,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm _ (8:Int),
    Int.mul_left_comm _ (8:Int),Int.mul_comm _ (24:Int),Int.mul_comm _ (192:Int),
    Int.mul_left_comm _ (24:Int),Int.mul_left_comm _ (192:Int)] at t ⊢
  omega

theorem costAt {m : Moments} (ok : verify m) (a b c d : Bool) (l : Int) (hl : 2≤l) :
    let f := bit a+bit c
    let g := bit b+bit d
    let h := f+2*bit b
    let k := g+2*bit c
    let slope := dot m f g f g*l*l - 2*dot m f g h k*l+dot m h k h k
    6*sqSum m a b c d*(l*l-1)+18*slope ≤ cap m a b c d*l*(l*l-1) := by
  have s := Cube.nonneg (ok a b c d).1 hl
  simp only [Cube.atL,deficit,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_one,
    Int.mul_assoc,Int.neg_mul] at s ⊢
  omega

#print axioms Cube.nonneg
#print axioms costAt
end TripleSearch

import WordPhases
namespace TripleSearch

namespace Rolling
open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

def row (x : Seq) (i j : Nat) := x (j+i)
def mass (x : Seq) (n i : Nat) := total n (row x i)
def moment (x : Seq) (n i : Nat) := rising (row x i) n
def raw (x : Seq) (n i : Nat) := total n (fun j => (j:Int)*row x i j)

theorem advance (x : Seq) (n i : Nat) :
    mass x n (i+1) = mass x n i+x (n+i)-x i := by
  unfold mass
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total.eq_2 _ n]
    simp only [row,Nat.succ_add,Nat.add_succ]
    omega

theorem rawAdvance (x : Seq) (n i : Nat) :
    raw x n (i+1) = raw x n i + (n:Int)*x (n+i)-mass x n (i+1) := by
  unfold raw mass
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total.eq_2 _ n,total.eq_2 _ n]
    simp only [row,Nat.succ_add,Nat.add_succ,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,Int.natCast_succ,Nat.add_zero]
    omega

theorem fromRaw (x : Seq) (n i : Nat) :
    moment x n i=2*raw x n i-n*mass x n i+mass x n i := by
  simp only [moment,rising,raw,mass,Int.sub_mul,Int.add_mul,Int.one_mul,
    Int.mul_assoc,Carrier.add,Carrier.sub,left]

theorem move (x : Seq) (n i : Nat) :
    moment x n (i+1)-moment x n i=
    ((n:Int)+1)*x i+((n:Int)-1)*x (n+i)-2*mass x n i := by
  rw [fromRaw,fromRaw,rawAdvance,advance]
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.sub_mul,Int.one_mul]
  omega

#print axioms advance
#print axioms move
def ends (x : Seq) (n : Nat) (y : Seq) (m h : Nat) :=
  ∀ j, j<h → x j=y j ∧ x (n+j)=y (m+j)

def boundary (x : Seq) (n i : Nat) := total i (fun j => x j+x (n+j))

variable {x y : Seq} {n m i : Nat}

/-- One identity covers both reductions. The change in a pair moment
comes only from changing length and changing the unshifted count. -/
theorem changeAt (h : ends x n y m i) :
    mass x n i-mass x n 0 = mass y m i-mass y m 0 ∧
    (moment x n i-moment x n 0)-(moment y m i-moment y m 0) =
      ((n:Int)-m)*boundary x n i-2*(i:Int)*(mass x n 0-mass y m 0) := by
  induction i with
  | zero => simp [boundary,total]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨a,b⟩ := h i (by omega)
    constructor
    · rw [advance,advance,a,b]; omega
    have e := move x n i
    have f := move y m i
    rw [←a,←b] at f
    rw [show boundary x n (i+1) = boundary x n i+(x i+x (n+i)) by
          unfold boundary; rw [total]]
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_sub,
      Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_one] at e f v ⊢
    omega

theorem sameLength (h : ends x n y n i) :
    (moment x n i-moment x n 0)-(moment y n i-moment y n 0) =
      -2*(i:Int)*(mass x n 0-mass y n 0) := by
  rw [(changeAt h).2,Int.sub_self,Int.zero_mul,Int.zero_sub,Int.neg_mul,Int.neg_mul]

theorem sameGramInputs (h : ends x n y n i)
    (e : mass x n 0=mass y n 0) :
    mass x n i-mass x n 0 = mass y n i-mass y n 0 ∧
    moment x n i-moment x n 0=moment y n i-moment y n 0 := by
  have a := sameLength h
  rw [e,Int.sub_self,Int.mul_zero] at a
  exact ⟨(changeAt h).1,by omega⟩

theorem longer (h : ends x n y (n+k) i) (b : Int)
    (count : mass y (n+k) 0=mass x n 0+(k:Int)*b) :
    moment y (n+k) i-moment y (n+k) 0 =
      moment x n i-moment x n 0+(k:Int)*(boundary x n i-2*(i:Int)*b) := by
  have a := (changeAt h).2
  have cancel (u v : Int) : u-(u+v) = -v := by omega
  rw [count,Int.natCast_add,cancel,cancel,Int.neg_mul,Int.mul_neg] at a
  rw [Int.mul_sub,show (k:Int)*(2*(i:Int)*b)=2*(i:Int)*((k:Int)*b) by ac_rfl]
  omega

#print axioms changeAt
#print axioms sameLength
#print axioms sameGramInputs
#print axioms longer
end Rolling
end TripleSearch

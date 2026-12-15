import TripleDual
namespace TripleSearch

open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

def touched (x : Nat → Bool) (i : Nat) := bit ((x i != x (i+1)) || (x (i+1) != x (i+2)))
def mix (x : Nat → Bool) (i : Nat) :=
  732051*bit (x (i+1))+267949*bit (x (i+2))-1000000*bit (x i)

def sites (x : Nat → Bool) (W : Nat) :=
  change x 0+total W (touched x)+change x W

theorem edge (x : Nat → Bool) (i : Nat) :
    mix x i*mix x i ≤ 535899000000*touched x i+
      464102000000*(change x i-change x (i+1)) := by
  unfold mix change touched
  rw [show i+1+1=i+2 by omega]
  cases x i <;> cases x (i+1) <;> cases x (i+2) <;> decide

theorem active (x : Nat → Bool) (W : Nat) :
    total W (sq (mix x)) ≤ 535899000000*sites x W := by
  have a : total W (sq (mix x)) ≤ 535899000000*total W (touched x)+
      464102000000*(change x 0-change x W) := by
    induction W with
    | zero => simp [total]
    | succ W ih =>
      have t := edge x W
      rw [total,total.eq_2 _ W]
      unfold sq at *
      omega
  have b : 0≤change x 0 := by simp [change,bit]
  have c : 0≤change x W := by simp [change,bit]
  unfold sites; omega

def cover (x : Nat → Bool) (W : Nat) : Seq :=
  fun i => if i=0 then change x 0 else
           if i=W+1 then change x W else touched x (i-1)

theorem coverSum (x : Nat → Bool) (W : Nat) :
    total (W+2) (cover x W)=sites x W := by
  unfold sites
  rw [total,Nat.add_comm W 1,splitSum]
  have a : total W (fun j => cover x W (1+j))=total W (touched x) := by
    apply congrSum; intro j hj
    rw [cover,if_neg (by omega),if_neg (by omega),show 1+j-1=j by omega]
  rw [a,Nat.add_comm 1 W]
  simp [total,cover]

/-- A length ≥3 binary arithmetic block is constant, including both ends.
Thus all interior sites of each block have zero incidence. -/
inductive EdgeCover (f : Seq) : Nat → Nat → Prop where
  | empty : EdgeCover f 0 0
  | snoc {i l r : Nat} : EdgeCover f i r → 0<l →
      (∀ j, 0<j → j+1<l → f (i+j)=0) → EdgeCover f (i+l) (r+1)

theorem coverBound {f : Seq} {N r : Nat} (e : EdgeCover f N r) (b : ∀ i, f i≤1) :
    total N f ≤ 2*(r:Int) := by
  induction e with
  | empty => simp [total]
  | @snoc i l r h pos mid ih =>
    rw [splitSum,Int.natCast_add,Int.natCast_one]
    by_cases u : l=1
    · rw [u]; simp only [total,Nat.add_zero,Int.zero_add]; have := b i; omega
    obtain ⟨m,rfl⟩ : ∃ m, l=m+2 := ⟨l-2,by omega⟩
    have v : total m (fun j => f (i+(1+j)))=0 := by
      apply emptySum; intro j hj; apply mid <;> omega
    rw [total.eq_2 _ (m+1),Nat.add_comm m 1,splitSum 1 m,v]
    simp only [total,Int.zero_add,Nat.add_zero]
    have := b i
    have := b (i+(1+m))
    omega

theorem pieceCount {x : Nat → Bool} {W r : Nat}
    (e : EdgeCover (cover x W) (W+2) r) : sites x W≤2*(r:Int) := by
  rw [←coverSum]
  apply coverBound e
  intro i
  have t (v : Bool) : bit v≤1 := by cases v <;> decide
  unfold cover change touched; split <;> first | apply t | split <;> apply t

#print axioms edge
#print axioms active
#print axioms pieceCount
end TripleSearch

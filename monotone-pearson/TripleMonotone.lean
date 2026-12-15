import TripleText
namespace TripleSearch

open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError
def front (a b : Bool) : Int := if b then -(1000000*bit a+171573) else -2000000*bit a
def inner (a b : Bool) : Int := if b then front a b else 0
def back (c : Bool) := 343146*bit c
def finalBit (c d : Bool) := 1656854*bit c+343146*bit d
def monoNode (x : Nat → Bool) (j : Nat) := 2000000*bit (x j)+343146*bit (x (j+1))
def potentials (a b c d : Bool) :=
  6862920000000+1254833411342*(bit (a != b)-bit (c != d))

theorem costs : ∀ a b c d : Bool,
    let u := front a b
    let v := inner a b
    let r := back c
    let s := finalBit c d
    u≤0 ∧ v≤0 ∧ 0≤r ∧ 0≤s ∧
    u*u+v*v+r*r+s*s≤potentials a b c d ∧
    u+v= -(2000000*bit a+343146*bit b) ∧
    r+s= 2000000*bit c+343146*bit d := by decide

theorem oneSite : ∀ a b d : Bool,
    let t := 1656854*bit b+343146*bit d-2000000*bit a
    t*t≤potentials a b b d := by decide

theorem pool (a b : Bool) (x y : Int) (o : x≤y) :
    -(2000000*bit a+343146*bit b)*x + 2000000*bit b*(x-y)
      ≤ front a b*x+inner a b*y := by
  cases a <;> cases b <;>
    simp [front,inner,bit,Bool.toNat,Int.mul_sub,Int.neg_mul] <;> omega

theorem firstTerm (f : Seq) (n : Nat) (h : ∀ j, j<n+1 → f j≤0) : total (n+1) f≤f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have p := ih (fun j hj => h j (by omega))
    have v := h (n+1) (by omega)
    rw [total]; omega

theorem lastTerm (f : Seq) (n : Nat) (h : ∀ j, j<n+1 → f j≤0) : total (n+1) f≤f n := by
  have p := mono n f (fun _ => 0) (fun j hj => h j (by omega))
  rw [Carrier.flat,Int.mul_zero] at p
  rw [total]; omega

theorem frontBack (x : Nat → Bool) (y : Seq) (n : Nat)
    (ord : ∀ j, j<n+1 → y j≤y (j+1)) :
    total (n+2) (BinaryPearson.flux (monoNode x) y) ≤
      front (x 0) (x 1)*y 0 + inner (x 0) (x 1)*y 1 +
      back (x (n+2))*y n + finalBit (x (n+2)) (x (n+3))*y (n+1) := by
  let f := fun j => 2000000*bit (x (j+1))*(y j-y (j+1))
  let g := fun j => 343146*bit (x (j+2))*(y j-y (j+1))
  have a := firstTerm f n (fun j hj =>
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (by decide) (by simp [bit]))
      (Int.sub_nonpos_of_le (ord _ hj)))
  have b := lastTerm g n (fun j hj =>
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (by decide) (by simp [bit]))
      (Int.sub_nonpos_of_le (ord _ hj)))
  have p := pool (x 0) (x 1) (y 0) (y 1) (ord 0 (by omega))
  rw [BinaryPearson.discreteIBP]
  have t : total (n+1) (fun j => monoNode x (j+1)*(y j-y (j+1))) = total (n+1) f+total (n+1) g := by
    rw [←Carrier.add]; apply congrSum; intro j _; unfold monoNode f g; rw [Int.add_mul]
  rw [t]
  change total (n+1) f ≤ 2000000*bit (x 1)*(y 0-y 1) at a
  change total (n+1) g ≤ 343146*bit (x (n+2))*(y n-y (n+1)) at b
  simp only [monoNode,back,finalBit,Nat.zero_add,show n+1+1=n+2 by omega,show n+2+1=n+3 by omega,Int.neg_mul,
    Int.add_mul,Int.mul_assoc,Int.mul_sub] at p a b ⊢
  omega

#print axioms costs
#print axioms oneSite
#print axioms frontBack
end TripleSearch

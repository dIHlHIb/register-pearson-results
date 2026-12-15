import PeakTile
namespace TripleSearch

namespace Trains.Pack
open Ledger Coherent BlockError CorrelationKernel

theorem power (b : Int) (i j : Nat) : b^(i+j)=b^i*b^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ b j,Int.mul_assoc]

theorem liftPow (b : Int) (i j : Nat) (h : i≤j) : b^i ∣ b^j :=
  ⟨b^(j-i),by rw [←power,Nat.add_sub_of_le h]⟩

theorem divisible (a : Int) (n : Nat) (f : Seq)
    (e : ∀ i, i<n → a ∣ f i) : a ∣ total n f := by
  induction n with
  | zero => exact ⟨0,by simp [total]⟩
  | succ n ih => exact Int.dvd_add (ih fun i hi => e i (by omega)) (e n (by omega))

theorem modSum (a : Int) (n : Nat) (f g : Seq)
    (e : ∀ i, i<n → a ∣ f i-g i) : a ∣ total n f-total n g := by
  rw [←Carrier.sub]
  exact divisible _ _ _ e

def low (b : Int) (p n : Nat) (f : Seq) := total n (fun i => f i*b^(p-i))

def high (b : Int) (n : Nat) (f : Seq) := total n (fun i => f i*b^i)

theorem row (b : Int) (p n i : Nat) (f g : Seq) (fit : n≤p+1) (hi : i<n) :
    b^p ∣ f i*b^i*low b p n g - total (p+1) (fun d =>
      (if i+d<n then f i*g (i+d) else 0)*b^(p-d)) := by
  let u : Seq := fun j => f i*b^i*(g j*b^(p-j))
  let v : Seq := fun d => (if i+d<n then f i*g (i+d) else 0)*b^(p-d)
  have first : b^p ∣ total i u := by
    apply divisible
    intro j hj
    have eq : u j=f i*g j*b^(i+(p-j)) := by unfold u; rw [power]; ac_rfl
    rw [eq]
    exact Int.dvd_trans (liftPow _ _ _ (by omega)) (Int.dvd_mul_left _ _)
  have last : total (n-i) (fun j => u (i+j))=total (p+1) v := by
    rw [truncate (n-i) (p+1) v (by omega) (by
        intro j hj _; simp [v,show ¬i+j<n by omega])]
    apply congrSum; intro j hj
    unfold u v
    rw [if_pos (show i+j<n by omega),
      show p-j=i+(p-(i+j)) by omega,power]
    ac_rfl
  have eq : f i*b^i*low b p n g=total n u := (PatternBound.left _ _ _).symm
  rw [eq]
  change b^p ∣ total n u-total (p+1) v
  have h := splitSum i (n-i) u
  rw [Nat.add_sub_of_le (by omega),last] at h
  rwa [h,Int.add_sub_cancel]

theorem product (b : Int) (p n : Nat) (f g : Seq) (fit : n≤p+1) :
    b^p ∣ high b n f*low b p n g - low b p (p+1) (fun d => slide n d f g) := by
  let w := fun i d => (if i+d<n then f i*g (i+d) else 0)*b^(p-d)
  have h := modSum (b^p) n (fun i => f i*b^i*low b p n g)
    (fun i => total (p+1) (w i)) (fun i hi => row b p n i f g fit hi)
  have right (q : Nat) (x : Seq) (a : Int) :
      total q (fun i => x i*a)=total q x*a := by
    rw [Int.mul_comm,←PatternBound.left]
    apply congrSum;intro i _;rw [Int.mul_comm]
  rw [right _ (fun i => f i*b^i),PatternBound.swap n (p+1) w] at h
  have e : total (p+1) (fun d => total n (fun i => w i d))=
      low b p (p+1) (fun d => slide n d f g) := by
    apply congrSum;intro d _
    exact right _ _ _
  rw [e] at h
  exact h

#print axioms power
#print axioms liftPow
#print axioms divisible
#print axioms modSum
#print axioms row
#print axioms product
end Trains.Pack
end TripleSearch

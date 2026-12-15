import BinaryNeighbors
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

variable {z e w : Seq} {H : Int}
theorem sumSlice (e : Seq) (l : j+n≤W) :
    total n (fun i => sq e (i+j)) ≤ total W (sq e) := by
  have a := energyPos j e
  have b := energyPos (W-(j+n)) (shift e (j+n))
  conv => rhs; rw [show W=j+n+(W-(j+n)) by omega,splitSum,splitSum]
  have p : (fun i => sq e (i+j))=(fun i => sq e (j+i)) := by
    funext i; rw [Nat.add_comm]
  rw [p]
  change _ ≤ _ + _ + total _ (sq (shift e (j+n)))
  omega

theorem markPiece (pos : 0≤H) (h : localData H z w y e (n+1)) (o : ordered y n) :
    96* total (n+1) (marked H z w) ≤
      96* (marked H z w 0 + marked H z w n) + 3*total (n+1) (sq e) := by
  cases n with
  | zero =>
    have := (markedBound H z w 0).1
    have := energyPos (0+1) e
    conv => lhs; simp [total]
    omega
  | succ n =>
    have p := mono n (fun j => 96*marked H z w (j+1))
      (fun j => sq e j + sq e (j+1) + sq e (j+2)) (fun j hj => insideCost pos h o (by omega))
    rw [left,Carrier.add,Carrier.add] at p
    have a := sumSlice (n:=n) (W:=n+1+1) (j:=0) e (by omega)
    have b := sumSlice (n:=n) (W:=n+1+1) (j:=1) e (by omega)
    have c := sumSlice (n:=n) (W:=n+1+1) (j:=2) e (by omega)
    have t : total (n+1) (marked H z w)=
        marked H z w 0+total n (fun j => marked H z w (j+1)) := by
      rw [Nat.add_comm n 1,splitSum]
      simp only [total,Int.zero_add,Nat.add_comm 1]
    change total n (sq e) ≤ total (n+1+1) (sq e) at a
    conv => lhs; rw [total,t]
    omega

theorem localTail (h : localData H z w y e (m+n)) :
    localData H (shift z m) (shift w m) (shift y m) (shift e m) n := by
  constructor
  · intro j hj; exact h.1 (m+j) (by omega)
  intro j hj
  simpa only [neighbors,shift,Nat.add_assoc] using h.2 (m+j) (by omega)

theorem markTotal (pos : 0≤H) (p : Parts y W s) (h : localData H z w y e W) :
    96*total W (marked H z w) ≤
      96*(marked H z w 0 + (s:Int)*(H*H)) + 3*total W (sq e) := by
  induction p generalizing z w e with
  | single f m o =>
    have t := markPiece pos h o
    have := (markedBound H z w m).2
    simp only [Int.natCast_one,Int.one_mul]
    omega
  | @join f n m s head tail ih =>
    have pre : localData H z w f e (m+1) :=
      ⟨fun i hi => h.1 i (by omega),fun i hi => h.2 i (by omega)⟩
    have a := markPiece pos pre head
    have b := ih (localTail h)
    have c := jointBound (h.2 m (by omega)) H
    change 96*total (n+1) (fun i => marked H z w (m+1+i)) ≤
      96*(marked H z w (m+1) + (s:Int)*(H*H)) +
      3*total (n+1) (fun i => sq e (m+1+i)) at b
    rw [splitSum,splitSum (m+1) (n+1) (sq e),Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul]
    omega

#print axioms markPiece
#print axioms markTotal
end BinaryPearson

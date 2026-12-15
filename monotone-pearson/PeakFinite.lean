import PeakProof
namespace TripleSearch

namespace Trains.Finite

def bits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k => k%2+bits n (k/2)

def trains : List Tile → Nat
  | [] => 0
  | v::vs => 8*bits 32 v.count+trains vs

def extent : List Tile → Nat
  | [] => 0
  | v::vs => 8*v.count*v.span+extent vs

def N : Nat := 10^18
def G : Nat := 10^7
def W : Nat := 822290555716920000000000
def C : Nat := W/8
def k : Nat := 8597768253
def A : Int := 8*205586016980224274591744
def energy : Int := 8*41117203396044868945168032558003142656

set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

theorem countFit : peaks.all (fun v => decide (v.count<2^32))=true := by decide +kernel

theorem accounting : 8*K peaks+trains peaks+5=k ∧
    extent peaks=8*6153113720 ∧ trains peaks=1624 ∧
    2*traceScore peaks 0=A ∧ 8*E peaks=energy := by decide +kernel

theorem space : W%8=0 ∧ 2*((trains peaks+1)*(N+60)+C+N)+extent peaks<W ∧
    W*5000=2391*(2*k*G*G) := by decide +kernel

def raw (d : Nat) : Int := (2*C:Int)*(2*traceScore peaks d)-C*A
def norm : Int := (2*C:Int)*(2*C)*energy+(2*C:Int)*A*A

theorem levels (d : Nat) : raw d=if d=0 then C*A else -(C*A) := by
  by_cases h : d=0
  · rw [raw,h,accounting.2.2.2.1,if_pos rfl,Int.mul_assoc]
    omega
  rw [raw,single _ (by omega),if_neg h]
  simp

theorem numerical : 0<(C:Int)*A ∧ 0<norm ∧
    (W:Int)*norm≤4*G*G*((C:Int)*A*(C*A)) := by decide +kernel

theorem margin (d : Nat) : (0<raw d ↔ d=0) ∧
    (W:Int)*norm≤4*G*G*(raw d*raw d) := by
  have h := numerical
  rw [levels]
  split
  · exact ⟨by omega,h.2.2⟩
  · rw [Int.neg_mul_neg]
    exact ⟨by omega,h.2.2⟩

theorem demand {R : Type} (t : Search R N) (f : Int → R)
    (ok : ∀ u : Fin N, answer t (fun _ => f (-(C*A)))≠
      answer t (fun i => f (raw (gap i.val u.val)))) :
    10^18≤(path t (fun _ => f (-(C*A)))).length := by
  have h := needed t (fun _ => f (-(C*A)))
    (fun u i => f (raw (gap i.val u.val))) 1
    (fun _ _ e => by dsimp; rw [levels,if_neg (by omega)]) ok
  simpa [N] using h

#print axioms countFit
#print axioms accounting
#print axioms space
#print axioms levels
#print axioms numerical
#print axioms margin
#print axioms demand
end Trains.Finite
end TripleSearch

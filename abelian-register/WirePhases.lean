import WireLocks
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout
variable {p Q : Nat} {r a : Int} {w : Nat → Mask} {dec : Dual J → Nat} {q : Nat → Int}

open Classical
def Aligned52 (q : Nat → Int) :=
  ∃ c : Nat, (c=0 ∨ c=4) ∧ ∀ x : Nat, x≤255 → q x=((x:Int)+c)/52

theorem commonPart {s : List Row} {n b : Nat} {P T : Row → Prop}
    (l : Large s n P) (u : missing T s≤b) : Large s (n-b) (fun f => P f ∧ T f) := by
  have g (x : List Row) : missing (fun f => P f ∧ T f) x ≤ missing P x+missing T x := by
    induction x with
    | nil => simp [missing]
    | cons f x ih =>
      rw [missing,missing,missing]
      by_cases h : P f <;> by_cases k : T f <;> simp only [h,k,and_self,if_true,if_false,
        false_and,and_false,true_and] <;> omega
  have := l.count
  by_cases y : b≤n
  · have := g s; exact Large.obtainMany (by omega)
  have a (x : List Row) : missing (fun f => P f ∧ T f) x≤x.length := by
    induction x with
    | nil => simp [missing]
    | cons f x ih => rw [missing,List.length_cons];split <;> omega
  have := a s
  exact Large.obtainMany (by omega)

theorem twoOrigins (g : Division52 q) (s : Quiet q) : Aligned52 q := by
  obtain ⟨c,b,H⟩ := g
  refine ⟨c,?_,H⟩
  have := H 100 (by decide)
  have := H 103 (by decide)
  unfold Quiet at s;omega

def SparseGrid (Q n L : Nat) (e : Code (Dual J)) :=
  ∃ r a : Int, r%2=1 ∧ (16*(Q:Int)) ∣ a+a ∧
    Large (asList e n) (n-302) (fun f => Division52 (projected Q r a f)) ∧
    Large (asList e n) (n-302-L) (fun f => Aligned52 (projected Q r a f))

theorem sparseAxis (big : 7≤k)
    (fit : Register.Works (4*2^k) 255 D e dec)
    (width : J=k+4) (cost : 2*D+2≤204*2^k)
    (locality : ∀ i, LocalBits (w i) (e i))
    (few : lowBits w (4*2^k)+302<4*2^k) :
    SparseGrid (2^k) (4*2^k) (lowBits w (4*2^k)) e := by
  obtain ⟨p,_,m,r,a,y,d,h⟩ := optimalStructure big fit width cost
  have l := commonPart h (lowMissing (Q:=2^k) (r:=r) (a:=a) locality)
  have v : p=624 := by
    obtain ⟨s,_,b,z⟩ := l
    cases s with
    | nil => simp at b;omega
    | cons f s =>
      obtain ⟨q,n⟩ := z f (by simp)
      have := forceGain q n
      omega
  subst p
  exact ⟨r,a,y,d,h.reduce (Nat.le_refl _) (fun _ q => division q),
    l.reduce (Nat.le_refl _) (fun _ q => twoOrigins (division q.1) q.2)⟩


#print axioms sparseAxis
end RegisterLimit.Binary

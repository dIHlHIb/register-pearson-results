import GolayRamp
namespace TripleSearch

namespace Trains

theorem upwards (f : Nat → Int) (n d : Nat) (lo : d<n)
    (conv : ∀ i, d≤i → i+2≤n → 2*f (i+1)≤f i+f (i+2))
    (rise : f d<f (d+1)) : f d<f n := by
  by_cases e : d+1=n
  · rwa [←e]
  have u := conv d (by omega) (by omega)
  have v := upwards f n (d+1) (by omega) (fun i h m => conv i (by omega) m) (by change f (d+1)<f (d+2); omega)
  omega
termination_by n-d

theorem envelope (f : Nat → Int) (l r : Nat)
    (conv : ∀ i, l≤i → i+2≤r → 2*f (i+1)≤f i+f (i+2))
    (a : f l≤0) (b : f r≤0) (d : Nat) (lo : l≤d) (hi : d≤r) : f d≤0 := by
  induction d with
  | zero => rwa [show 0=l by omega]
  | succ d ih =>
    by_cases e : l=d+1
    · rwa [←e]
    have := ih (by omega) (by omega)
    by_cases c : f d<f (d+1)
    · by_cases g : d+1=r
      · rwa [g]
      have p := conv d (by omega) (by omega)
      have := upwards f r (d+1) (by omega) (fun j h m => conv j (by omega) m) (by change f (d+1)<f (d+2); omega)
      omega
    omega

theorem near (h d : Nat) (e : d+2≤h) :
    response h d+response h (d+2)-2*response h (d+1)= -2 := by
  simp only [response,if_pos (show d≤h by omega),if_pos e,if_pos (show d+1≤h by omega),
    Int.natCast_add,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,
    Int.mul_comm 2 (d:Int)]
  omega

theorem distant (h d : Nat) (lo : h≤d) :
    response h d=if d≤2*h then (d:Int)*d-2*((h:Int)*d) else 0 := by
  by_cases e : d=h
  · subst d; simp only [response,if_pos (show h≤h by omega),if_pos (show h≤2*h by omega)]
    omega
  simp [response,show ¬d≤h by omega]

theorem far (h d : Nat) (lo : h≤d) (hi : d+2≤2*h) :
    response h d+response h (d+2)-2*response h (d+1)=2 := by
  rw [distant h d lo,distant h (d+2) (by omega),distant h (d+1) (by omega),
    if_pos (show d≤2*h by omega),if_pos hi,if_pos (show d+1≤2*h by omega)]
  simp only [Int.natCast_add,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,
    Int.mul_comm 2 (d:Int)]
  omega

structure Scale where
  h : Nat
  w : Int
  m : Nat

def signal : List Scale → Nat → Int
  | [],_ => 0
  | r::rs,d => r.w*response r.h d+signal rs d

def mass : List Scale → Int
  | [] => 0
  | r::rs => r.w+mass rs

def valid : Nat → List Scale → Bool
  | _,[] => true
  | h,r::rs => decide (r.h=h ∧ 0<r.m ∧ 0<r.w ∧ mass rs≤r.w ∧ signal (r::rs) h≤0)
    && valid (2*h) rs

theorem curvature (h d : Nat) (rs : List Scale) (ok : valid h rs=true) (hi : d+2≤h) :
    signal rs d+signal rs (d+2)-2*signal rs (d+1)= -(2*mass rs) := by
  induction rs generalizing h with
  | nil => simp [signal,mass]
  | cons r rs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have u := ih (2*h) ok.2 (by omega)
    have s := congrArg (fun x => r.w*x) (near r.h d (by have := ok.1.1; omega))
    dsimp only at s
    simp only [Int.mul_add,Int.mul_sub,Int.mul_neg,Int.mul_left_comm r.w 2,
      Int.mul_comm r.w 2] at s
    simp only [mass,signal]
    omega

theorem negative (h d : Nat) (rs : List Scale) (ok : valid h rs=true) (lo : h≤d) :
    signal rs d≤0 := by
  induction rs generalizing h d with
  | nil => simp [signal]
  | cons r rs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨v,_,_,bound,a⟩,tail⟩ := ok
    have beyond (i : Nat) (hi : 2*h≤i) : signal (r::rs) i≤0 := by
      have s : response r.h i=0 := by
        rw [v,distant h i (by omega)]
        split
        · rw [show i=2*h by omega,show (↑(2*h):Int)=(h:Int)+h by omega]
          simp only [Int.mul_add,Int.add_mul];omega
        rfl
      rw [signal,s,Int.mul_zero,Int.zero_add]
      exact ih _ _ tail hi
    by_cases e : 2*h≤d
    · exact beyond d e
    refine envelope (signal (r::rs)) h (2*h) ?_ a (beyond _ (by omega)) d lo (by omega)
    intro i low hi
    have u := curvature _ i rs tail hi
    have s := congrArg (fun x => r.w*x) (far r.h i (by omega) (by omega))
    dsimp only at s
    simp only [Int.mul_add,Int.mul_sub,Int.mul_left_comm r.w 2,Int.mul_comm r.w 2] at s
    simp only [signal]
    omega

#print axioms upwards
#print axioms envelope
#print axioms near
#print axioms distant
#print axioms far
#print axioms curvature
#print axioms negative
end Trains
end TripleSearch

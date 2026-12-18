import ProfileCompact
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}

def gainTable (J : Nat) : Code (Dual J)
  | 0,x => entry J (x/51%3:Nat) (decide (3≤x/51))
  | 1,x => entry J (x/51:Nat) false
  | _+2,x => entry J (x/2*2/51:Nat) false

def gainRead (D : Nat) (s : Dual J) := 51*s.1.val+153*s.2.val+D

def gainLabels : Nat → Nat
  | 0 => 6
  | 1 => 6
  | _+2 => 5

theorem entryFst (J z : Nat) (b : Bool) (h : z<2^J) : (entry J (z:Int) b).1.val=z := by
  rw [entryNat]
  first | (simp only [Fin.val_ofNat',Nat.mod_eq_of_lt h]; done) | simp [Fin.val_ofNat',Nat.mod_eq_of_lt h]

theorem entrySnd (J z y : Nat) (h : y≤255) :
    (entry J (z:Int) (decide (3≤y/51))).2.val=y/51/3 := by
  by_cases g : 3≤y/51
  · have e : (entry J (z:Int) true).2.val=1 := by first | rfl | decide | simp [entry]
    rw [decide_eq_true g,e]; omega
  · have e : (entry J (z:Int) false).2.val=0 := by first | rfl | decide | simp [entry]
    rw [decide_eq_false g,e]; omega

theorem gainSum (J s : Nat) (v : Fits (s+2) 255 x) :
    ∃ z : Nat, z+1≤4*(s+2) ∧ msg (s+2) (gainTable J) x=entry J z (decide (3≤x 0/51)) ∧
      51*z+153*(x 0/51/3)≤count (s+2) x ∧
      count (s+2) x+2≤51*z+153*(x 0/51/3)+51*(s+2) := by
  induction s with
  | zero =>
    have a := v 0 (by omega)
    have b := v 1 (by omega)
    have c : count (0+2) x=x 0+x 1 := by simp [count]
    refine ⟨x 1/51+x 0/51%3,by omega,?_,by rw [c];omega,by rw [c];omega⟩
    change entry J (x 1/51:Nat) false+(entry J (x 0/51%3:Nat) (decide (3≤x 0/51))+0)=_
    rw [RegisterLower.rightZero,←entryAdd,Bool.false_xor,Int.natCast_add]
  | succ s ih =>
    obtain ⟨z,u,m,l,r⟩ := ih (fun i h => v i (by omega))
    have a := v (s+2) (by omega)
    have c : count (s+1+2) x=count (s+2) x+x (s+2) := by first | rfl | simp [count]
    refine ⟨x (s+2)/2*2/51+z,by omega,?_,by rw [c];omega,by rw [c];omega⟩
    change entry J (x (s+2)/2*2/51:Nat) false+msg (s+2) (gainTable J) x=_
    rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]

theorem gainSumAll (J : Nat) (v : Fits t 255 x) (p : 2≤t) :
    ∃ z : Nat, z+1≤4*t ∧ msg t (gainTable J) x=entry J z (decide (3≤x 0/51)) ∧
      51*z+153*(x 0/51/3)≤count t x ∧
      count t x+2≤51*z+153*(x 0/51/3)+51*t := by
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  exact gainSum J s v

theorem gainWorks (size : 2^J=4*t) (pos : 2≤t) (cost : 51*t≤2*D+2) :
    Register.Works t 255 D (gainTable J) (gainRead D) := by
  intro x u
  obtain ⟨z,v,q,l,r⟩ := gainSumAll J u pos
  have lz : z<2^J := by omega
  have h0 : x 0≤255 := u 0 (by omega)
  rw [q]
  unfold gainRead
  rw [entryFst J z _ lz,entrySnd J z _ h0]
  omega

theorem gainCovers (J t D i : Nat) :
    Covers t (gainTable J) (gainRead D) i (gainLabels i) := by
  match i with
  | 0 =>
    refine ⟨fun x => x/51,fun x h => ?_,?_⟩
    · show x/51<6
      omega
    intro x y hx hy g
    have g' : x/51=y/51 := g
    apply profileOf
    show entry J ((x/51%3:Nat):Int) (decide (3≤x/51))=entry J ((y/51%3:Nat):Int) (decide (3≤y/51))
    rw [g']
  | 1 =>
    refine ⟨fun x => x/51,fun x h => ?_,?_⟩
    · show x/51<6
      omega
    intro x y hx hy g
    have g' : x/51=y/51 := g
    apply profileOf
    show entry J ((x/51:Nat):Int) false=entry J ((y/51:Nat):Int) false
    rw [g']
  | i+2 =>
    refine ⟨fun x => x/2*2/51,fun x h => ?_,?_⟩
    · show x/2*2/51<5
      omega
    intro x y hx hy g
    have g' : x/2*2/51=y/2*2/51 := g
    apply profileOf
    show entry J ((x/2*2/51:Nat):Int) false=entry J ((y/2*2/51:Nat):Int) false
    rw [g']

theorem gainCountAux (s : Nat) : count (s+2) gainLabels=5*(s+2)+2 := by
  induction s with
  | zero => first | decide | rfl | simp [count,gainLabels]
  | succ s ih =>
    have c : count (s+1+2) gainLabels=count (s+2) gainLabels+gainLabels (s+2) := by
      first | rfl | simp [count]
    have g : gainLabels (s+2)=5 := rfl
    omega

theorem gainCount (p : 2≤t) : count t gainLabels=5*t+2 := by
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  exact gainCountAux s

theorem gainJoint (size : 2^J=4*t) (pos : 2≤t) (cost : 51*t≤2*D+2) :
    ∃ (e : Code (Dual J)) (dec : Dual J → Nat) (n : Nat → Nat),
      Register.Works t 255 D e dec ∧ (∀ i, i<t → Covers t e dec i (n i)) ∧
      count t n=5*t+2 :=
  ⟨gainTable J,gainRead D,gainLabels,gainWorks size pos cost,
    fun i _ => gainCovers J t D i,gainCount pos⟩

def gainBits : Nat → Mask
  | 0 | 1 => fun _ => true
  | _+2 => fun j => decide (1≤j)

theorem gainLocal (J i : Nat) : LocalBits (gainBits i) (gainTable J i) := by
  intro x y a b p
  have h (j : Nat) (l : 1≤j) (u : j<8) : bit x j=bit y j := by
    apply p _ u
    match i with
    | 0 | 1 => rfl
    | i+2 => exact decide_eq_true l
  have q : x/2=y/2 := by
    have h1 := h 1 (by decide) (by decide)
    have h2 := h 2 (by decide) (by decide)
    have h3 := h 3 (by decide) (by decide)
    have h4 := h 4 (by decide) (by decide)
    have h5 := h 5 (by decide) (by decide)
    have h6 := h 6 (by decide) (by decide)
    have h7 := h 7 (by decide) (by decide)
    simp only [bit,show 2^1=2 by decide,show 2^2=4 by decide,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h1 h2 h3 h4 h5 h6 h7
    omega
  match i with
  | 0 | 1 =>
    have e := p 0 (by decide) rfl
    simp [bit] at e
    rw [show x=y by omega]
  | i+2 => simp [gainTable,q]

theorem gainBudget (pos : 2≤t) : reads gainBits t=7*t+2 := by
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  clear pos
  unfold reads
  induction s with
  | zero => decide
  | succ s ih =>
    have q : costBits (gainBits (s+2))=7 := by rw [gainBits];decide
    rw [show s+1+2=s+2+1 by omega,count,q];omega

theorem gainSupported (size : 2^J=4*t) (pos : 2≤t) (cost : 51*t≤2*D+2) :
    Joint J t D (7*t+2) (5*t+2) :=
  ⟨gainTable J,gainRead D,gainBits,gainLabels,gainWorks size pos cost,
    wireLocal (fun i _ => gainLocal J i),Nat.le_of_eq (gainBudget pos),
    fun i _ => gainCovers J t D i,Nat.le_of_eq (gainCount pos)⟩

#print axioms gainSupported
#print axioms gainJoint
end RegisterLimit.Binary

import ProfileTrade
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

/-- Seven classes on the upper five bits of the first byte. -/
def phaseId (x : Nat) :=
  if x/8<6 then 0 else if x/8<12 then 1 else if x/8<13 then 2 else
  if x/8<19 then 3 else if x/8<25 then 4 else if x/8<26 then 5 else 6

def phaseMain (x : Nat) := (phaseId x + (if phaseId x<3 then 0 else 1))/2

def phaseFlag (x : Nat) := decide (phaseId x=1 ∨ phaseId x=4 ∨ phaseId x=6)

theorem phaseRange : ∀ i : Fin 256, phaseMain i≤3 ∧
    52*phaseMain i+(if phaseFlag i then 48 else 0)≤i.val ∧
    i.val≤52*phaseMain i+(if phaseFlag i then 48 else 0)+51 := by decide +kernel

def compactTable (J : Nat) : Code (Dual J)
  | 0,x => entry J (phaseMain x) (phaseFlag x)
  | _+1,x => entry J (x/52:Nat) false

theorem compactSum (J : Nat) (v : RegisterLower.Fits t 255 x) (p : 0<t) :
    ∃ z : Nat, z<4*t ∧ msg t (compactTable J) x=entry J z (phaseFlag (x 0)) ∧
      52*z+(if phaseFlag (x 0) then 48 else 0)≤count t x ∧
      count t x≤52*z+(if phaseFlag (x 0) then 48 else 0)+51*t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    have a := v t (by omega)
    cases t with
    | zero =>
      have H := phaseRange ⟨x 0,by omega⟩
      change phaseMain (x 0)≤3 ∧ _ at H
      refine ⟨phaseMain (x 0),by omega,?_,?_⟩
      · change entry J _ _+0=_
        rw [RegisterLower.rightZero]
      simpa only [count,Nat.zero_add,Nat.add_zero,Nat.mul_one] using H.2
    | succ t =>
      obtain ⟨z,u,m,r,w⟩ := ih (fun i l => v i (by omega)) (by omega)
      refine ⟨x (t+1)/52+z,by omega,?_,by rw [count];omega,by rw [count];omega⟩
      change entry J (x (t+1)/52:Nat) false+msg (t+1) (compactTable J) x=_
      rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]

def compactRead (D : Nat) (s : Dual J) :=
  52*s.1.val+(if s.2=1 then 48 else 0)+D

theorem compactWorks (size : 2^J=4*t) (pos : 0<t) (cost : 51*t≤2*D) :
    Register.Works t 255 D (compactTable J) (compactRead D) := by
  intro x u
  obtain ⟨z,v,q,l,r⟩ := compactSum J u pos
  have lz : z<2^J := by omega
  rw [q,compactRead,entryNat]
  simp only [Fin.val_ofNat',Nat.mod_eq_of_lt lz]
  cases w : phaseFlag (x 0) <;> rw [w] at l r <;> simp at * <;> omega


def compactMask (i : Nat) : Mask := if i=0 then fun j => decide (3≤j) else highOnly

theorem compactBits (J i : Nat) : LocalBits (compactMask i) (compactTable J i) := by
  cases i with
  | succ i => exact wrapLocal J (i+1)
  | zero =>
    intro x y u v p
    have a : x/8=y/8 := by
      have h3 := p 3 (by decide) (by simp [compactMask])
      have h4 := p 4 (by decide) (by simp [compactMask])
      have h5 := p 5 (by decide) (by simp [compactMask])
      have h6 := p 6 (by decide) (by simp [compactMask])
      have h7 := p 7 (by decide) (by simp [compactMask])
      simp only [bit,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h3 h4 h5 h6 h7
      omega
    have q : phaseId x=phaseId y := by unfold phaseId;rw [a]
    simp [compactTable,phaseMain,phaseFlag,q]

def compactPrice : Nat → Nat
  | 0 => 7
  | _+1 => 5

theorem compactTotals (p : 0<t) :
    reads compactMask t+1=6*t ∧ count t compactPrice=5*t+2 := by
  unfold reads
  induction t with
  | zero => omega
  | succ t ih =>
    rw [count,count]
    cases t with
    | zero => decide
    | succ t =>
      have := ih (by omega)
      rw [compactPrice,show costBits (compactMask (t+1))=6 by simp [compactMask];decide]
      omega

/-- An extra two local symbols above the five-symbol average suffice
    to get strictly below the minimum support at the smaller alphabet. -/
theorem compactJoint (size : 2^J=4*t) (pos : 0<t) (cost : 51*t≤2*D) :
    Joint J t D (6*t-1) (5*t+2) := by
  obtain ⟨a,b⟩ := compactTotals pos
  refine ⟨_,_,compactMask,compactPrice,compactWorks size pos cost,
    wireLocal (fun i _ => compactBits J i),by omega,?_,by omega⟩
  intro i _
  cases i with
  | zero =>
    refine ⟨phaseId,fun x _ => ?_,?_⟩
    · change phaseId x<7;unfold phaseId;repeat' first | decide | split
    intro x y _ _ e
    apply profileOf
    simp [compactTable,phaseMain,phaseFlag,e]
  | succ i =>
    refine ⟨fun x => x/52,fun x h => (show x/52<5 by omega),?_⟩
    intro x y _ _ g
    change x/52=y/52 at g
    apply profileOf
    simp [compactTable,g]

theorem tightSixLess (big : 8≤k) (cost : 2*D+2=51*2^k) (E : Nat) :
    WithinTaps (k+2) (2^k) E (6*2^k-1) ↔ D+1≤E := by
  constructor
  · rintro ⟨e,d,w,h,u,p⟩
    exact (oneBitGap big cost E).mp ⟨e,d,w,h,u,by omega⟩
  intro v
  have V : 2^(k+2)=4*2^k := widePower rfl 2
  obtain ⟨e,d,w,_,h,u,p,_⟩ := compactJoint (D:=E) V (Nat.two_pow_pos k) (by omega)
  exact ⟨e,d,w,h,u,p⟩

#print axioms compactWorks
#print axioms compactJoint
#print axioms tightSixLess
end RegisterLimit.Binary

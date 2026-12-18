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

namespace CenteredEstimate

def startQ (x : Nat) := min ((x-8)/52) 3
def startBit (x : Nat) := decide (52*startQ x+50≤x)
def phase (i : Nat) := 4*(i%2)
def part (i x : Nat) :=
  if i=0 then 52*startQ x+(if startBit x then 50 else 0)
  else 52*((x+phase i)/52)
def loss (i x : Nat) := x+phase i-part i x

def tables (J : Nat) : Code (Dual J)
  | 0,x => entry J (startQ x) (startBit x)
  | i+1,x => entry J ((x+phase (i+1))/52:Nat) false

def readOut (t D : Nat) (p : Dual J) :=
  52*p.1.val+(if p.2=1 then 50 else 0)+(D-2*t)

theorem singleRow : ∀ x : Fin 256, startQ x≤3 ∧ part 0 x≤x.val ∧ loss 0 x≤49 := by decide +kernel

theorem sums (J : Nat) (v : Fits t 255 x) (p : 0<t) :
    ∃ z : Nat, z<4*t ∧ msg t (tables J) x=entry J z (startBit (x 0)) ∧
      52*z+(if startBit (x 0) then 50 else 0)+count t (fun i => loss i (x i))=count t x+4*(t/2) ∧
      count t (fun i => loss i (x i))+2≤51*t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have a := v t (by omega)
    cases t with
    | zero =>
      obtain ⟨w,g,k⟩ := singleRow ⟨x 0,by omega⟩
      change startQ (x 0)≤3 at w
      change part 0 (x 0)≤x 0 at g
      change loss 0 (x 0)≤49 at k
      refine ⟨startQ (x 0),by omega,?_,?_⟩
      · change entry J _ _+0=_
        rw [RegisterLower.rightZero]
      simp only [count,loss,phase,part,if_true] at *
      omega
    | succ t =>
      obtain ⟨z,u,m,r,w⟩ := ih (fun i l => v i (by omega)) (by omega)
      let q := (x (t+1)+phase (t+1))/52
      have U : q≤4 := by unfold q phase;omega
      refine ⟨q+z,by omega,?_,?_⟩
      · change entry J (q:Nat) false+msg (t+1) (tables J) x=_
        rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]
      have G : loss (t+1) (x (t+1))≤51 ∧
          52*q+loss (t+1) (x (t+1))=x (t+1)+phase (t+1) := by
        simp only [loss,part,Nat.succ_ne_zero,if_false,q];omega
      rw [show count (t+1+1) x=count (t+1) x+x (t+1) from rfl,count]
      unfold phase at G;omega

theorem unbiasedRun (size : 2^J=4*t) (pos : 0<t) (cost : 2*D+2=51*t) (h : Fits t 255 x) :
    readOut t D (msg t (tables J) x)+count t (fun i => loss i (x i))=count t x+D ∧
    count t x≤readOut t D (msg t (tables J) x)+D ∧ readOut t D (msg t (tables J) x)≤count t x+D := by
  obtain ⟨z,v,q,l,r⟩ := sums J h pos
  have lz : z<2^J := by omega
  rw [q,readOut,entryNat]
  simp only [Fin.val_ofNat',Nat.mod_eq_of_lt lz]
  cases w : startBit (x 0) <;> rw [w] at l <;> simp at * <;> omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
theorem moments :
    count 256 (loss 0)=6176 ∧ count 256 (loss 1)=6624 ∧ count 256 (loss 2)=6432 := by
  decide +kernel

theorem mass (p : 0<t) :
    count t (fun i => count 256 (loss i))+256=6432*t+192*(t/2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [count]
    cases t with
    | zero => rw [count,moments.1]
    | succ t =>
      have := ih (by omega)
      by_cases a : (t+1)%2=0
      · have e : loss (t+1)=loss 2 := by
          funext x;simp [loss,phase,part,a]
        rw [e,moments.2.2];omega
      have e : loss (t+1)=loss 1 := by
        funext x;simp [loss,phase,part,show (t+1)%2=1 by omega]
      rw [e,moments.2.1];omega

/-- Finite batches of arbitrary size, including correlated columns. -/
theorem unbiased (size : 2^J=4*t) (pos : 0<t) (cost : 2*D+2=51*t)
    (N : Nat) (X : Nat → Inputs) (h : ∀ j, j<N → Fits t 255 (X j))
    (uniform : ∀ i, i<t → ∀ f : Nat → Nat, 256*count N (fun j => f (X j i))=N*count 256 f) :
    count N (fun j => readOut t D (msg t (tables J) (X j)))=count N (fun j => count t (X j)) := by
  have V (n : Nat) (l : n≤t) :
      256*count n (fun i => count N (fun j => loss i (X j i)))=
        N*count n (fun i => count 256 (loss i)) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [count,show count (n+1) (fun i => count 256 (loss i))=
        count n (fun i => count 256 (loss i))+count 256 (loss n) from rfl,
        Nat.mul_add,Nat.mul_add,ih (by omega),uniform n l (loss n)]
  have S := V t (by omega)
  have m := mass pos
  rw [show count t (fun i => count 256 (loss i))=256*D by omega, Nat.mul_left_comm,
      Counting.transpose t N (fun i j => loss i (X j i))] at S
  have eq : count N (fun j => readOut t D (msg t (tables J) (X j)) + count t (fun i => loss i (X j i)))=
      count N (fun j => count t (X j)+D) := by
    apply Nat.le_antisymm
    · exact Counting.mono _ _ _ fun j l => Nat.le_of_eq (unbiasedRun size pos cost (h j l)).1
    exact Counting.mono _ _ _ fun j l => Nat.le_of_eq (unbiasedRun size pos cost (h j l)).1.symm
  rw [Counting.add,Counting.add N (fun j => count t (X j)),Counting.const] at eq
  omega

theorem localTable (J i : Nat) : LocalBits (wiring i) (tables J i) := by
  intro x y u v p
  have q : x/4=y/4 := by
    have h2 := p 2 (by decide) (by simp [wiring])
    have h3 := p 3 (by decide) (by simp [wiring])
    have h4 := p 4 (by decide) (by simp [wiring])
    have h5 := p 5 (by decide) (by simp [wiring])
    have h6 := p 6 (by decide) (by simp [wiring])
    have h7 := p 7 (by decide) (by simp [wiring])
    simp only [bit,show 2^2=4 by decide,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h2 h3 h4 h5 h6 h7
    omega
  cases i with
  | zero =>
    have h := p 1 (by decide) (by simp [wiring])
    change x/2%2=y/2%2 at h
    have C : startQ x=startQ y := by unfold startQ;omega
    have E : startBit x=startBit y := by
      unfold startBit;rw [C];apply decide_eq_decide.mpr;omega
    rw [tables,tables,C,E]
  | succ i =>
    have C : (x+phase (i+1))/52=(y+phase (i+1))/52 := by unfold phase;omega
    rw [tables,tables,C]

theorem localAlphabet (J t D i : Nat) :
    Covers t (tables J) (readOut t D) i (prices i) := by
  cases i with
  | zero =>
    refine ⟨fun x => 2*startQ x+(startBit x).toNat,?_,?_⟩
    · intro x _
      change 2*startQ x+(startBit x).toNat<8
      cases startBit x <;> simp [startQ] <;> omega
    intro a b _ _ g
    apply profileOf
    change 2*startQ a+(startBit a).toNat=2*startQ b+(startBit b).toNat at g
    have h : startQ a=startQ b ∧ startBit a=startBit b := by
      revert g;cases startBit a <;> cases startBit b <;> simp <;> omega
    rw [tables,tables,h.1,h.2]
  | succ i =>
    refine ⟨fun x => (x+phase (i+1))/52,fun x u => (show (x+phase (i+1))/52<5 by unfold phase;omega),?_⟩
    intro a b _ _ h
    change (a+phase (i+1))/52=(b+phase (i+1))/52 at h
    apply profileOf
    rw [tables,tables,h]

theorem attained (size : 2^J=4*t) (pos : 0<t) (cost : 2*D+2=51*t) :
    Register.Works t 255 D (tables J) (readOut t D) ∧
    Reads t wiring (tables J) (readOut t D) ∧ reads wiring t=6*t+1 ∧
    (∀ i, i<t → Covers t (tables J) (readOut t D) i (prices i)) ∧ count t prices=5*t+3 :=
  ⟨fun _ h => (unbiasedRun size pos cost h).2, wireLocal (fun i _ => localTable J i),
    tapPrice pos,fun i _ => localAlphabet J t D i,pricesCount pos⟩

#print axioms attained
#print axioms unbiased
#print axioms unbiasedRun
end CenteredEstimate
end RegisterLimit.Binary

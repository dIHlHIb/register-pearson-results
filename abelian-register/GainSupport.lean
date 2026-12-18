import Gain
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
variable {n : Nat → Nat}

namespace GainSupport

def total (q : Nat → Nat → Int) (x : Inputs) : Nat → Int
  | 0 => 0
  | t+1 => total q x t + q t (x t)

def Form (t : Nat) (e : Code (Dual J)) (dec : Dual J → Nat) :=
  ∃ (q : Nat → Nat → Int) (c : Int),
    ∀ x, Fits t 255 x → (dec (msg t e x):Int)=c+51*total q x t

theorem hit : ∀ j : Fin 8, ∀ r : Fin 51,
    edge r.val j.val ∨ edge (r.val+51) j.val ∨ edge (r.val+102) j.val ∨
    edge (r.val+153) j.val ∨ edge (r.val+204) j.val := by
  decide +kernel

theorem localPrice {b : Mask} {g : Nat → Int} (h : LocalBits b g) :
    ∃ x y : Nat, x≤255 ∧ y≤255 ∧ 58≤(costBits b:Int)+
        ((x:Int)-51*g x)-((y:Int)-51*g y) := by
  obtain ⟨y,u,_,lo⟩ := extreme (fun _ => True) (fun x => (x:Int)-51*g x)
    (show 0≤255 by decide) trivial
  let r := (y+50)%51
  have k (x : Nat) (l : x≤255) (c : x%51=r) :
      (y:Int)-51*g y+50≤(x:Int)-51*g x := by
    have := lo x l trivial
    unfold r at c;omega
  by_cases a : 8≤costBits b
  · have := k r (by unfold r;omega) (by unfold r;omega)
    exact ⟨r,y,by unfold r;omega,u,by omega⟩
  have H : ∃ j, j<8 ∧ b j=false ∧ 8≤costBits b+2^j := by
    apply Classical.byContradiction;intro no
    have L (j : Nat) (u : j<8) (v : 8≤costBits b+2^j) : b j=true :=
      by cases e : b j;exact (no ⟨j,u,e,v⟩).elim;rfl
    have T : 8≤costBits b := by
      have Q : costBits b = (b 0).toNat+(b 1).toNat+(b 2).toNat+(b 3).toNat+(b 4).toNat+(b 5).toNat+(b 6).toNat+(b 7).toNat := by simp [costBits,count]
      have h7 := L 7 (by decide) (by rw [show 2^7=128 by decide];omega)
      have h6 := L 6 (by decide) (by rw [show 2^6=64 by decide];simp only [h7,Bool.toNat_true] at Q <;> omega)
      have h5 := L 5 (by decide) (by rw [show 2^5=32 by decide];simp only [h7,h6,Bool.toNat_true] at Q <;> omega)
      have h4 := L 4 (by decide) (by rw [show 2^4=16 by decide];simp only [h7,h6,h5,Bool.toNat_true] at Q <;> omega)
      have h3 := L 3 (by decide) (by rw [show 2^3=8 by decide];simp only [h7,h6,h5,h4,Bool.toNat_true] at Q <;> omega)
      have h2 := L 2 (by decide) (by rw [show 2^2=4 by decide];simp only [h7,h6,h5,h4,h3,Bool.toNat_true] at Q <;> omega)
      have h1 := L 1 (by decide) (by rw [show 2^1=2 by decide];simp only [h7,h6,h5,h4,h3,h2,Bool.toNat_true] at Q <;> omega)
      have h0 := L 0 (by decide) (by rw [show 2^0=1 by decide];simp only [h7,h6,h5,h4,h3,h2,h1,Bool.toNat_true] at Q <;> omega)
      simp [h0,h1,h2,h3,h4,h5,h6,h7,costBits,count]
    exact a T
  obtain ⟨j,l,e,v⟩ := H
  obtain ⟨x,s,p⟩ : ∃ x, edge x j ∧ x%51=r := by
    have V := hit ⟨j,l⟩ ⟨r,by unfold r;omega⟩
    dsimp only at V
    rcases V with V|V|V|V|V <;> exact ⟨_,V,by unfold r;omega⟩
  have z := k x (by have := s.1;omega) p
  have eq : g x=g (x+2^j) := h _ _ (by have := s.1;omega) s.1
    (fun a u h => s.2 ⟨a,u⟩ (by intro q;change a=j at q;rw [q,e] at h;contradiction))
  exact ⟨_,_,s.1,u,by rw [←eq];omega⟩


theorem totalChange (q : Nat → Nat → Int) (x : Inputs) (a b i t : Nat) :
    total q (replaceAt x i a) t-total q (replaceAt x i b) t =
      if i<t then q i a-q i b else 0 := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total,total]
    by_cases e : t=i
    · subst t;simp [replaceAt] at *;omega
    rw [show replaceAt x i a t=x t by simp [replaceAt,e],
        show replaceAt x i b t=x t by simp [replaceAt,e]]
    split at ih <;> split <;> omega

theorem lower (fit : Register.Works t 255 D e dec) (used : Reads t w e dec)
    (model : Form t e dec) : 58*t≤reads w t+2*D := by
  obtain ⟨q,c,g⟩ := model
  have B (i : Nat) (u : i<t) : LocalBits (w i) (q i) := by
    intro a b l v z
    have y := bitProfile used i a b l v z
    let x : Inputs := fun _ => 0
    have K : Fits t 255 x := fun _ _ => Nat.zero_le _
    have Y : dec (msg t e (replaceAt x i a))=dec (msg t e (replaceAt x i b)) :=
      congrFun y ⟨x,K⟩
    have A := g _ (replaced (i:=i) K l)
    have C := g _ (replaced (i:=i) K v)
    have Z := totalChange q x a b i t
    rw [if_pos u] at Z
    omega
  have P (i : Nat) : ∃ p : Nat × Nat, i<t →
      p.1≤255 ∧ p.2≤255 ∧ 58≤(costBits (w i):Int)+
        ((p.1:Int)-51*q i p.1)-((p.2:Int)-51*q i p.2) := by
    by_cases v : i<t
    · obtain ⟨a,b,h,k,r⟩ := localPrice (B i v)
      exact ⟨(a,b),fun _ => ⟨h,k,r⟩⟩
    exact ⟨(0,0),fun u => (v u).elim⟩
  let x := fun i => (P i).choose.1
  let y := fun i => (P i).choose.2
  have U : Fits t 255 x := fun i u => ((P i).choose_spec u).1
  have V : Fits t 255 y := fun i u => ((P i).choose_spec u).2.1
  have T (n : Nat) (u : n≤t) : 58*(n:Int)≤(reads w n:Int)+
      ((count n x:Int)-51*total q x n)-((count n y:Int)-51*total q y n) := by
    induction n with
    | zero => simp [reads,count,total]
    | succ n ih =>
      have := ih (by omega)
      have Z : 58≤(costBits (w n):Int)+((x n:Int)-51*q n (x n))-((y n:Int)-51*q n (y n)) :=
        ((P n).choose_spec (by omega)).2.2
      unfold reads at *
      rw [count,count,count,total,total]
      omega
  have := T t (by omega)
  have := g x U
  have := g y V
  have := fit x U
  have := fit y V
  omega


def q51 : Nat → Nat → Int
  | 0, a | 1, a => (a/51 : Nat)
  | _+2, a => (a/2*2/51 : Nat)

theorem formula (size : 2^J=4*t) (pos : 2≤t) (D : Nat) :
    Form t (gainTable J) (gainRead D) := by
  refine ⟨q51,D,?_⟩
  intro x u
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  have L (s : Nat) (v : Fits (s+2) 255 x) :
      ∃ z : Nat, z+1≤4*(s+2) ∧ msg (s+2) (gainTable J) x=entry J z (decide (3≤x 0/51)) ∧
        total q51 x (s+2)=z+3*(↑(x 0/51/3):Int) := by
    induction s with
    | zero =>
      have a := v 0 (by omega)
      have b := v 1 (by omega)
      refine ⟨x 1/51+x 0/51%3,by omega,?_,?_⟩
      · change entry J (x 1/51:Nat) false+(entry J (x 0/51%3:Nat) (decide (3≤x 0/51))+0)=_
        rw [RegisterLower.rightZero,←entryAdd,Bool.false_xor,Int.natCast_add]
      simp [total,q51];omega
    | succ s ih =>
      obtain ⟨z,h,m,l⟩ := ih (fun i h => v i (by omega))
      have a := v (s+2) (by omega)
      refine ⟨x (s+2)/2*2/51+z,by omega,?_,?_⟩
      · change entry J (x (s+2)/2*2/51:Nat) false+msg (s+2) (gainTable J) x=_
        rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]
      change total q51 x (s+2)+q51 (s+2) (x (s+2))=_
      rw [q51];omega
  obtain ⟨z,l,a,b⟩ := L s u
  rw [a,gainRead,entryFst J z _ (by omega),entrySnd J z _ (u 0 (by omega)),b]
  omega

theorem sharp (size : 2^J=4*t) (pos : 2≤t) (cost : 51*t=2*D+2) (R : Nat) :
    (∃ (e : Code (Dual J)) (d : Dual J → Nat) (w : Nat → Mask),
      Register.Works t 255 D e d ∧ Reads t w e d ∧ Form t e d ∧ reads w t≤R) ↔ 7*t+2≤R := by
  constructor
  · rintro ⟨e,d,w,v,u,h,p⟩
    have := lower v u h;omega
  intro r
  exact ⟨_,_,gainBits,gainWorks size pos (by omega),wireLocal (fun i _ => gainLocal J i),
    formula size pos D,by rw [gainBudget pos];omega⟩

#print axioms lower
#print axioms formula
#print axioms sharp
end GainSupport
end RegisterLimit.Binary

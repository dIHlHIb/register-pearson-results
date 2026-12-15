import AxisWord
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

variable {q : G → Int} {a b : Int} {l : List G} {E : Nat}

def Kills (G : Type) [Group G] (E : Nat) := ∀ x : G, mul x E=0
def Correct (S : G → Prop) (u E : Nat) (q : G → Int) (b : Int) :=
  0≤b ∧ q 0=0 ∧ (∀ x, S x → q (-x)= -q x) ∧ (∀ x, S x → -b≤q x ∧ q x≤b) ∧
  ∀ x z k, Track S q x z → -2*b≤z-k*E → z-k*E≤2*b → Ball S (20*u) x

theorem generator (s : Centered S) (r : ∀ x, S x → q (-x)= -q x)
    (e : Track S q x a) (hp : 0<a) :
    ∃ v h, (0:Int)<h ∧ Track S q v h ∧ ∀ y, S y → q y/h*h=q y := by
  let P := fun i : Nat => 0<i ∧ ∃ y, Track S q y i
  obtain ⟨k,⟨hk,v,hv⟩,small⟩ := RegisterLower.least P a.toNat
    ⟨by omega,x,by rw [Int.toNat_of_nonneg (by omega : 0≤a)];exact e⟩
  have hh : (k:Int)≠0 := by omega
  refine ⟨v,k,by omega,hv,?_⟩
  intro y hy
  have t := (Track.one (q:=q) hy).join (hv.times s r (-(q y/k)))
  have w := Int.ediv_add_emod (q y) k
  rw [Int.mul_comm] at w
  rw [Int.neg_mul,show q y + -(q y/k*k) = q y%k by omega] at t
  have l := Int.emod_nonneg (q y) hh
  have m := Int.emod_lt (q y) hh
  by_cases n : 0 < q y%k
  · have a' := small (q y%k).toNat ⟨by omega,_,by rw [Int.toNat_of_nonneg l];exact t⟩
    omega
  omega

theorem scaleTrack {h : Int} (eq : ∀ y, S y → q y/h*h=q y)
    (e : Track S (fun y => q y/h) x a) : Track S q x (a*h) := by
  induction e with
  | nil => rw [Int.zero_mul]; exact .nil
  | @cons y _ _ hy _ ih =>
    dsimp only
    rw [Int.add_mul,eq y hy]
    exact .cons hy ih

theorem shiftZ (z : Int) : shift (0:G) z=0 := by
  have t (n : Nat) : mul (0:G) n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [mul,zero_add,ih]
  rw [shift,t,t,oppZero,zero_add]

theorem Track.remove {h : Int} (s : Centered S) (r : ∀ x, S x → q (-x)= -q x)
    (kill : Kills G E) (unit : Track S q y h) (e : Track S q x (a*h)) (k : Int) :
    Track S q x ((a-k*E)*h) := by
  have t := unit.times s r E
  rw [shiftN,kill] at t
  have v := e.join (t.times s r (-k))
  rwa [shiftZ,rightZero,Int.neg_mul,←Int.mul_assoc,←Int.sub_eq_add_neg,←Int.sub_mul] at v

namespace Net
local notation "P" => dest g l u
local notation "D" => num g l u
local notation "Q" => load g l u

theorem corrected (p : Net S g u l) (kill : Kills G E) : ∃ q b, Correct S u E q b := by
  have hg := Track.one (q:=Q) p.axis.1
  have pos := List.length_pos_of_mem p.base
  obtain ⟨y,h,hp,unit,eq⟩ := generator p.sym p.odd hg (by rw [p.onAxis];omega)
  let C := l.length*(3*u)
  let b := (C:Int)/h
  have abs (x : G) (hx : S x) : -b≤Q x/h ∧ Q x/h≤b := by
    have r := p.loadBound (p.letter hx)
    have a : Q x/h ≤ b := (Int.le_ediv_iff_mul_le hp).mpr (by rw [eq x hx];unfold C;omega)
    have d : -(Q x/h) ≤ b :=
      (Int.le_ediv_iff_mul_le hp).mpr (by rw [Int.neg_mul,eq x hx];unfold C;omega)
    omega
  refine ⟨fun x => Q x/h,b,Int.ediv_nonneg (by omega) (by omega),?_,?_,abs,?_⟩
  · dsimp only; rw [p.atOrigin,Int.zero_ediv]
  · intro x hx
    apply Int.eq_of_mul_eq_mul_left (show h≠0 by omega)
    rw [Int.mul_comm,Int.mul_comm h,Int.neg_mul,eq x hx,eq _ (p.sym.2 x hx),p.odd x hx]
  intro x z k e lo hi
  apply p.shortWord (Track.remove p.sym p.odd kill unit (scaleTrack eq e) k)
  have j := Int.ediv_mul_le C (show h≠0 by omega)
  have a := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt hp)
  have d := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt hp)
  rw [Int.mul_assoc] at a
  rw [Int.mul_assoc 2] at d
  unfold b C at *
  omega

end Net
#print axioms Net.corrected
end RegisterLimit

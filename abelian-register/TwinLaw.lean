import TwinBounds
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}
variable {p v : List (Nat → G)} {C M : Nat}

variable {R : Nat}

theorem twinScale (rp : 0<R) (k : K=20*R) (a : M≤R*t) (b : M≤R*E)
    (ge : K≤M) : ∃ L, 0<L ∧ 10*L≤t ∧ 10*L≤E ∧ M≤K*L := by
  have kp : 0<K := by omega
  let L := M/K+1
  have d := Nat.div_add_mod M K
  have f := Nat.mod_lt M kp
  have i : K*L≤2*M := by unfold L;rw [Nat.mul_succ];omega
  have e : K*L=2*(R*(10*L)) := by rw [k,show 20=2*10 by decide];ac_rfl
  rw [e] at i
  refine ⟨L,Nat.succ_pos _,Nat.le_of_mul_le_mul_left ?_ rp,
    Nat.le_of_mul_le_mul_left ?_ rp,by unfold L;rw [Nat.mul_succ];omega⟩ <;> omega

def linearCharge (R : Nat) := 6400*(100*(20*R))

/-- Uniform in the group, all row tables and the decoder. -/
theorem linearLaw (p : Exponent G E) (ok : Achieves G t N D) (rp : 0<R)
    (a : sizeOfGroup G≤R*t) (b : sizeOfGroup G≤R*E) :
    frontier N t E≤((2*D+2*(N*linearCharge R):Nat):Int) := by
  obtain ⟨enc,dec,c⟩ := ok
  obtain ⟨l,r,perm,ready,size⟩ := reserveStrong N (tables enc t) p.2.1
  by_cases small : r.length≤linearCharge R
  · have pl := (fromBank c perm ready p.1).extra r.length
    have len := perm.length_eq
    rw [tableCount,List.length_append] at len
    rw [←len] at pl
    have := frontierIff.mp pl
    have := Nat.mul_le_mul_left N small
    omega
  have o : Safe N D (tables enc t) := fun _ _ _ u v => collisionCost c (.refl _) u v
  let K := 20*R
  have kp : 0<K := by unfold K;omega
  have first := makeDeep (C:=100*K) (by exact Nat.lt_of_not_le small) size
  have m : K≤sizeOfGroup G := by
    have g := first.1
    have h := Nat.mul_le_mul_left (100*K) (show 1≤100*K by omega)
    rw [Nat.mul_one] at h
    exact Nat.le_trans (by omega) (bound (bank N r))
  obtain ⟨L,lp,tl,ep,le⟩ := twinScale rp rfl a b m
  have main := deepExact kp lp ep (by rw [tableCount];exact tl) le p.2.1 o perm first
  rw [tableCount] at main
  omega
#print axioms linearLaw

end RegisterLimit

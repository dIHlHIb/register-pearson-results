import BoostRatio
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

def Deep (N C : Nat) (w : List (Nat → G)) :=
  25600*(C*C)<card (bank N w) ∧ w.length*C≤card (bank N w)

theorem makeDeep (large : 6400*C<w.length) (size : w.length*w.length≤1600*card (bank N w)) :
    Deep N C w := by
  have k := Nat.mul_lt_mul_of_pos_right large (show 0<w.length by omega)
  have j := Nat.mul_le_mul_right (6400*C) (Nat.le_of_lt large)
  rw [Nat.mul_assoc] at k
  rw [Nat.mul_assoc,←Nat.mul_assoc C,Nat.mul_comm C 6400,Nat.mul_assoc] at j
  rw [Nat.mul_comm w.length,Nat.mul_assoc] at j
  unfold Deep
  rw [Nat.mul_comm w.length C]
  omega

theorem deepBank (perm : v.Perm (l++w)) (start : Deep N C w) :
    ∃ a r, v.Perm (a++r) ∧ Deep N C r ∧ ∀ x, alphabet N a x → loss (bank N r) x≤C := by
  classical
  let F (i : Nat) := ∃ a r, v.Perm (a++r) ∧ Deep N C r ∧ r.length=i
  have fit : ∀ i, F i → i≤v.length := by
    rintro i ⟨a,r,t,_,rfl⟩
    rw [t.length_eq,List.length_append];omega
  obtain ⟨i,⟨a,r,j,⟨big,size⟩,len⟩,mx⟩ := natMaximum F v.length fit ⟨_,l,w,perm,start,rfl⟩
  refine ⟨a,r,j,⟨big,size⟩,?_⟩
  have small (f) (hf : f∈a) (x : Nat) (hx : x≤N) : loss (bank N r) (value f x)≤C := by
    by_cases b : loss (bank N r) (value f x)≤C
    · exact b
    have t := growBank hx r f
    have u := (List.perm_cons_erase hf).append_right r
    rw [List.cons_append] at u
    have s := mx (i+1) ⟨_,_,j.trans (u.trans List.perm_middle.symm),
       ⟨by omega, by rw [List.length_cons,Nat.succ_mul];omega⟩,by rw [List.length_cons,len]⟩
    omega
  rintro x (rfl|⟨f,hf,i,hi,e⟩)
  · simp [loss,commonZero]
  have k := small f hf i hi
  rcases e with rfl|rfl
  · exact k
  unfold loss;rw [commonOpp];exact k
#print axioms deepBank
end RegisterLimit

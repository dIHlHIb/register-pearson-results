import BankScale
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

def value (f : Nat → G) (x : Nat) := delta (f x) (f 0)
theorem baseValue (f : Nat → G) : value f 0=0 := opposite _

inductive Send (N : Nat) : List (Nat → G) → G → Nat → Prop
  | nil : Send N [] 0 0
  | cons {f : Nat → G} {l : List (Nat → G)} {x k : Nat} {s : G} :
      x≤N → Send N l s k → Send N (f::l) (value f x+s) (x+k)

def bank (N : Nat) (l : List (Nat → G)) (s : G) := ∃ k, Send N l s k

theorem zeroSend (N : Nat) (l : List (Nat → G)) : Send N l 0 0 := by
  induction l with
  | nil => exact .nil
  | cons f _ ih => simpa only [baseValue,zero_add,Nat.zero_add] using Send.cons (f:=f) (Nat.zero_le N) ih

theorem bankPositive (N : Nat) (r : List (Nat → G)) : 0<card (bank N r) :=
  positive ⟨0,zeroSend N r⟩

theorem growBank {i : Nat} (h : i≤N) (r : List (Nat → G)) (f : Nat → G) :
    card (bank N r)+loss (bank N r) (value f i) ≤ card (bank N (f::r)) := by
  let T := bank N r
  let X := value f i
  let U := fun x => T (-X+x)
  have e : card U=card T := translateCard (-X) T
  have t := inclExcl T U
  have a : card (fun x => T x ∧ U x)=common T X := commonOpp T X
  have b := commonLe T X
  have c : card (fun x => T x ∨ U x) ≤ card (bank N (f::r)) := by
    apply mono
    rintro y (⟨k,p⟩|⟨k,p⟩)
    · exact ⟨_,by simpa only [baseValue,zero_add] using Send.cons (f:=f) (Nat.zero_le N) p⟩
    have j := Send.cons (f:=f) h p
    change Send N (f::r) (X+(-X+y)) (i+k) at j
    rw [←add_assoc,opposite,zero_add] at j
    exact ⟨_,j⟩
  change card T + loss T X ≤ _
  unfold loss;omega

def alphabet (N : Nat) (l : List (Nat → G)) (x : G) :=
  x=0 ∨ ∃ f∈l, ∃ i, i≤N ∧ (x=value f i ∨ x= -value f i)

theorem letters (N : Nat) (l : List (Nat → G)) : Centered (alphabet N l) := by
  refine ⟨Or.inl rfl,?_⟩
  rintro x (rfl|⟨f,hf,i,hi,rfl|rfl⟩)
  · exact .inl oppZero
  · exact .inr ⟨_,hf,_,hi,.inr rfl⟩
  exact .inr ⟨_,hf,_,hi,.inl (oppOpp _)⟩

def Ready (N E : Nat) (l r : List (Nat → G)) :=
  r.length*r.length≤1600*(Group.elems (G:=G)).length ∧
    ∃ q b u, Correct (alphabet N l) u E q b ∧ ∀ x, Ball (alphabet N l) (20*u) x →
      ∃ y, bank N r y ∧ bank N r (x+y)

theorem reserveAux (kill : Kills G E) (n : Nat) (len : l.length≤n)
    (size : r.length*r.length≤1600*card (bank N r)) :
    ∃ l' r', (l++r).Perm (l'++r') ∧ Ready N E l' r' ∧
      r'.length*r'.length≤1600*card (bank N r') := by
  classical
  induction n using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    obtain ⟨u,hu,v,g⟩ := scaleChoice (bankPositive N r)
    by_cases more : ∃ f∈l, ∃ i, i≤N ∧ u≤8*loss (bank N r) (value f i)
    · obtain ⟨f,hf,i,hi,b⟩ := more
      have le := List.length_pos_of_mem hf
      have e := growBank hi r f
      have j := bankCap hu v size (w:=card (bank N (f::r))) (by omega)
      obtain ⟨l',r',perm,m⟩ := ih (n-1) (by omega) (l:=l.erase f) (r:=f::r)
        (by rw [List.length_erase_of_mem hf];omega) (by rw [List.length_cons];exact j)
      have a := (List.perm_cons_erase hf).append_right r
      rw [List.cons_append] at a
      exact ⟨_,_,a.trans (List.perm_middle.symm.trans perm),m⟩
    have small (x : G) (e : alphabet N l x) : loss (bank N r) x≤(u-1)/8 := by
      rcases e with rfl|⟨f,hf,i,hi,e⟩
      · simp [loss,commonZero]
      have t : ¬ u≤8*loss (bank N r) (value f i) := fun j => more ⟨_,hf,_,hi,j⟩
      rcases e with rfl|rfl
      · omega
      rw [loss,commonOpp];unfold loss at t;omega
    obtain ⟨c,t⟩ := nearBall small (bankPositive N r) (bankEdge hu g) v
    obtain ⟨q,b,h⟩ := axisCorrection (letters N l) hu c kill
    have := bound (bank N r)
    exact ⟨l,r,.refl _,⟨by omega,q,b,u,h,t⟩,size⟩

theorem reserveStrong (N : Nat) (l : List (Nat → G)) (kill : Kills G E) :
    ∃ w r, l.Perm (w++r) ∧ Ready N E w r ∧ r.length*r.length≤1600*card (bank N r) := by
  have t := reserveAux (N:=N) (r:=[]) kill _ (Nat.le_refl l.length) (by simp)
  simpa only [List.append_nil] using t
theorem reserve (N : Nat) (l : List (Nat → G)) (kill : Kills G E) :
    ∃ w r, l.Perm (w++r) ∧ Ready N E w r := by
  obtain ⟨w,r,h,t,_⟩ := reserveStrong N l kill
  exact ⟨_,_,h,t⟩
#print axioms reserveStrong
#print axioms reserve
end RegisterLimit

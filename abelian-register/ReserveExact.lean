import ReserveBad
import ReserveFund
import ChipRanges

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
variable {G : Type} [Group G]

theorem baseNeutral {d : G} {b g : List (Row G)}
    (good : ∀ a∈g, Coin d a) : bases (b++g)=bases b := by
  have all : bases g=0 := by
    induction g with
    | nil => rfl
    | cons a g ih =>
      rw [bases,(good a (by simp)).1.1,zero_add]
      exact ih (fun x h => good x (by simp [h]))
  induction b with
  | nil => exact all
  | cons a b ih => rw [List.cons_append,bases,ih,bases]

/-- The second inequality pays for the rare case of a base whose length
    is at least 224. The ordinary branch enforces the 31t plateau. -/
theorem collision {b g : List (Row G)} {d : G} {J D : Nat}
    (safe : Safe (b++g)) (valid : Valid (b++g) D) (zero : bases (b++g)=0)
    (coins : ∀ a∈g, Coin d a) (room : Ready g (b.length+J))
    (budget : 5*(Group.elems (G:=G)).length+total RowN.r (b++g)+66 <
      66*(b++g).length+5*(J+2)) :
    31*(b++g).length≤2*D ∨
    45*(b++g).length+183≤2*D+2*(Group.elems (G:=G)).length := by
  have := room.1
  have := room.2.1
  have caps := narrow safe coins (by omega : J≤total q g) budget
  have bz := zero
  rw [baseNeutral coins] at bz
  obtain ⟨j,u,v,bp,top,fee⟩ := chosen caps bz
  have span := (straightSpan (d:=d) (fun a h => (coins a h).2.1)).1
  have inj (i j : Nat) (lt : i<j) (le : j≤14) : mul d i≠mul d j :=
    injSpan (safe_tail safe) span i j lt (by omega)
  obtain ⟨x,y,gp,price⟩ := flex coins inj room j (by omega)
  have combined := rawAppend bp gp
  rw [add_comm,opposite] at combined
  have loss := rawCost valid zero combined
  have size := coinSize coins
  have used := Nat.le_trans (baseGrow safe) (bound _)
  rw [addTotal] at used
  rw [List.length_append]
  omega

theorem necessary {t M D J : Nat} (f : Register.Feasible t 255 D M)
    (fund : 21*(2*D)+112*M+8*(t+J+84)≤1484*t+112)
    (cap : 5*M+2*D+66<66*t+5*(J+2)) :
    31*t≤2*D ∨ 45*t+183≤2*D+2*M := by
  obtain ⟨G,s,rfl,e,dec,w⟩ := f
  obtain ⟨l,len,safe,v,z,r,_⟩ := labeledWitness w
  obtain ⟨d,g,b,p,good,lower⟩ := extract safe (by omega)
  have size := p.length_eq
  rw [List.length_append] at size
  have step := collision (J:=J) (safe_perm p safe) (valid_perm p v)
    (by rw [←basesPerm p,z]) good ⟨by omega,by omega,Or.inl (by omega)⟩
    (by rw [←totalPerm RowN.r p,←p.length_eq]; omega)
  rwa [←p.length_eq,len] at step

theorem next {M D : Nat} (f : Register.Feasible 256 255 D M) (lt : D<3968) :
    1881≤M := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨G,s,rfl,e,dec,w⟩ := f
  obtain ⟨l,len,safe,v,z,r,_⟩ := labeledWitness w
  obtain ⟨d,g,b,p,good,room⟩ := gather (J:=99) safe (by omega) (by omega)
  have := collision (safe_perm p safe) (valid_perm p v)
    (by rw [←basesPerm p,z]) good room
    (by rw [←totalPerm RowN.r p,←p.length_eq]; omega)
  rw [←p.length_eq,len] at this
  omega

theorem band {M D : Nat} (lo : 1782≤M) (hi : M≤1880) :
    Register.Feasible 256 255 D M ↔ 3968+16*(1793-M)≤D := by
  by_cases old : M≤1824
  · exact Bytes.lowerBand lo old
  constructor
  · intro f
    by_cases low : D<3968
    · have := next f low
      omega
    omega
  · intro err
    exact Register.implements ⟨by omega,_,_,DetUpper.padded_protocol
      256 255 D 256 32 (by decide) (by decide) (by omega) M (by omega)⟩

#print axioms collision
#print axioms necessary
#print axioms next
#print axioms band
end Slope.Reserve

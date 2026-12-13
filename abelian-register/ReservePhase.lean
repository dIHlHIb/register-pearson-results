import ReserveStructure

namespace Slope.Reserve
open UniqueSum UniqueSum.Group RegisterLower
variable {G : Type} [Group G] {t D J : Nat} {e : Code G}

/-- Classification using an interval of common differences and the
    compulsory growth of the other rows. The interval need not initially
    cover half the group. -/
theorem classification
    (many : 294≤t+J)
    (fund : 21*(2*D)+112*(Group.elems (G:=G)).length+8*(t+J)≤1484*t+112)
    (cap : 5*(Group.elems (G:=G)).length+2*D+66<66*t+5*(J+2))
    (strict : 2*D+2*(Group.elems (G:=G)).length<45*t+183)
    (size : (Group.elems (G:=G)).length<2*(7*t+1)) (cost : 2*D≤31*t) :
    (∃ dec, Register.Works t 255 D e dec) ↔ 31*t=2*D ∧ PhaseCode t 255 7 31 e := by
  constructor
  · rintro ⟨dec,w⟩
    obtain ⟨l,len,safe,v,z,r,labels⟩ := labeledWitness w
    obtain ⟨d,g,b,p,good,room⟩ := gather (J:=J) safe (by omega) (by omega)
    have n := p.length_eq
    have short := n
    rw [List.length_append] at short
    have := room.1
    have ss := safe_perm p safe
    have root : bases (b++g)=0 := by rw [←basesPerm p,z]
    have tot : total RowN.r (b++g)≤2*D := by rwa [←totalPerm RowN.r p]
    have caps := narrow ss good (by omega : J≤total q g) (by omega)
    obtain ⟨eq,shape⟩ := aligned ss (valid_perm p v) root good room (by omega)
      tot (by omega) caps
    have gen : Generates d := spanCyclic ss (seven shape) (by omega)
    have phases (i : Nat) (hi : i<t) : Phase 255 31 d (e i) := by
      have order := p.map RowN.f
      rw [labels] at order
      have mem := order.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_reverse.mpr
        (List.mem_range.mpr hi),rfl⟩)
      obtain ⟨a,ha,hf⟩ := List.mem_map.mp mem
      rw [←hf]
      exact (shape a ha).1
    have get (i : Nat) : ∃ h : Nat, h≤31 ∧
        (i<t → ∀ x, x≤255 → e i x=mul d ((x+h)/32)+e i 0) := by
      by_cases hi : i<t
      · obtain ⟨h,small,form⟩ := phases i hi
        exact ⟨h,small,fun _ => form⟩
      exact ⟨0,Nat.zero_le _,fun lt => False.elim (hi lt)⟩
    let h := fun i => Classical.choose (get i)
    have small : ∀ i, i<t → h i≤31 := fun i _ => (Classical.choose_spec (get i)).1
    have form : ∀ i, i<t → ∀ x, x≤255 → e i x=mul d ((x+h i)/32)+e i 0 :=
      fun i => (Classical.choose_spec (get i)).2
    exact ⟨by omega,d,h,gen,small,form,phaseCapacity w (by decide : 2≤7) (by decide)
      cost small form⟩
  · rintro ⟨eq,d,h,gen,small,form,space⟩
    exact phaseSufficient (by decide) (Nat.le_of_eq eq) small form gen space

theorem chip (size : (Group.elems (G:=G)).length≤1879) :
    (∃ dec, Register.Works 256 255 3968 e dec) ↔ PhaseCode 256 255 7 31 e :=
  (classification (e:=e) (t:=256) (D:=3968) (J:=99) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by decide)).trans (and_iff_right (by decide))

#print axioms classification
#print axioms chip
end Slope.Reserve

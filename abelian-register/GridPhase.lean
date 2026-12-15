import GridExact

/-! Classification in the interior of the plateau for all sufficiently
    large lengths, including 1,793 through 2,016 states at length 256. -/
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}

open RegisterLower Counting
variable {t D : Nat} {e : Code G}

theorem rigidity (many : 96≤t) (size : 8*(Group.elems (G:=G)).length≤63*t)
    (cost : 2*D≤31*t) :
    (∃ dec, Register.Works t 255 D e dec) ↔ 31*t=2*D ∧ PhaseCode t 255 7 31 e := by
  constructor
  · rintro ⟨dec,w⟩
    obtain ⟨l,len,safe,v,z,r,labels⟩ := labeledWitness w
    obtain ⟨d,n,ws,lower,upper,span⟩ := lift safe (by omega)
    have := other l
    have inj : Long d := fun i j ij hj => injSpan safe span i j ij (by omega)
    obtain ⟨cap,bd⟩ := widths ws
    obtain ⟨eq,form⟩ := force inj bd (by omega) v z r (by omega) (by omega) (by omega)
    have gen : Generates d := spanCyclic safe span (by omega)
    have phases (i : Nat) (hi : i<t) : Phase 255 31 d (e i) := by
      have mem : e i∈l.map RowN.f := by
        rw [labels]
        exact List.mem_map.mpr ⟨i,List.mem_reverse.mpr (List.mem_range.mpr hi),rfl⟩
      obtain ⟨a,ha,hf⟩ := List.mem_map.mp mem
      rw [←hf]
      exact form a ha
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

theorem classification (size : (Group.elems (G:=G)).length≤2016) :
    (∃ dec, Register.Works 256 255 3968 e dec) ↔ PhaseCode 256 255 7 31 e :=
  (rigidity (t:=256) (D:=3968) (e:=e) (by decide) (by omega) (by decide)).trans
    (and_iff_right (by decide))

#print axioms rigidity
#print axioms classification
end Slope.Grid

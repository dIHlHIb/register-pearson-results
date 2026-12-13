import PhaseGlobal
import PhaseCapacity

/-! Classify the complete set of encoders for which some decoder
    meets the minimax error on the full-alphabet plateau. -/
namespace Slope
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {t N c r D m A C E : Nat} {G : Type} [Group G] {e : Code G}

def PhaseCode (t N c r : Nat) (e : Code G) :=
  ∃ (d : G) (h : Nat → Nat), Generates d ∧ (∀ i, i<t → h i≤r) ∧
    (∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0) ∧
    c*t+count t (fun i => if h i=0 then 0 else 1) < (Group.elems (G:=G)).length

theorem phaseCriterion (hc : 2≤c) (rect : (r+1)*(c+1)=N+1) (p : StrictPrice N c r A C E)
    (limit : Enough t c r D (Group.elems (G:=G)).length A C E)
    (cost : 2*D≤r*t) :
    (∃ dec, Register.Works t N D e dec) ↔ r*t=2*D ∧ PhaseCode t N c r e := by
  constructor
  · rintro ⟨dec,w⟩
    obtain ⟨eq,d,gen,phases⟩ := phaseRestricted w hc rect p limit cost
    have get (i : Nat) : ∃ h : Nat, h≤r ∧
        (i<t → ∀ x, x≤N → e i x=mul d ((x+h)/(r+1))+e i 0) := by
      by_cases hi : i<t
      · obtain ⟨h,small,form⟩ := phases i hi
        exact ⟨h,small,fun _ => form⟩
      · exact ⟨0,Nat.zero_le _,fun lt => False.elim (hi lt)⟩
    let h := fun i => Classical.choose (get i)
    have small : ∀ i, i<t → h i≤r := fun i _ => (Classical.choose_spec (get i)).1
    have form : ∀ i, i<t → ∀ x, x≤N → e i x=mul d ((x+h i)/(r+1))+e i 0 :=
      fun i => (Classical.choose_spec (get i)).2
    exact ⟨eq,d,h,gen,small,form,phaseCapacity w hc rect cost small form⟩
  · rintro ⟨eq,d,h,gen,small,form,cap⟩
    exact phaseSufficient rect (Nat.le_of_eq eq) small form gen cap

theorem phaseClassification (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (size : (Group.elems (G:=G)).length≤c*t+1+m)
    (enough : 7*((r+1)*m)+2≤t) (cost : 2*D≤r*t) :
    (∃ dec, Register.Works t N D e dec) ↔ r*t=2*D ∧ PhaseCode t N c r e :=
  phaseCriterion hc rect (tangentStrict hc rect) (roomy hc size cost enough) cost

theorem phaseByte (ht : 2≤t) (cap : 57*(Group.elems (G:=G)).length≤406*t+56)
    (cost : 2*D≤31*t) :
    (∃ dec, Register.Works t 255 D e dec) ↔ 31*t=2*D ∧ PhaseCode t 255 7 31 e := by
  apply phaseCriterion (by decide : 2≤7) (by decide) priceByte _ cost
  intro b bt pay
  constructor
  · omega
  · by_cases low : 4*b ≤ (Group.elems (G:=G)).length
    · right; constructor <;> omega
    · left; omega

theorem chipClassification (size : (Group.elems (G:=G)).length≤1824) :
    (∃ dec, Register.Works 256 255 3968 e dec) ↔ PhaseCode 256 255 7 31 e :=
  (phaseByte (e:=e) (by decide : 2≤256) (by omega) (by decide : 2*3968≤31*256)).trans
    (and_iff_right (by decide))

#print axioms phaseCriterion
#print axioms phaseClassification
#print axioms phaseByte
#print axioms chipClassification
end Slope

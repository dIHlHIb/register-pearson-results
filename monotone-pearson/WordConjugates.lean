import WordRadicals
namespace TripleSearch

namespace OcticGroup

/-- First and second power coefficients of t and p, after clearing
one common positive factor. -/
def coefficients : List Int :=
  [-1504086353345914387470122606869562618116362031587813088128565429792807153864434130981271050806511060135554177251272461330924018,
   -1615840344377136800360715101649405323184837329238205010191664728108804858211407311751597966365637634323069662673000164961732353,
   952970453926172767456157127130360686901415531228957490564880579710198993604942437100385095220919587935551091635054717737112988,
   1911251067352346008401940303233979467431891099045679773532028956949889576093292248818078761415145842702697062501876492376101804]

def dependent (u v : Int) (ct : List Int) : Prop :=
  ∃ a b c d : Int, ct=[a,b,c,d] ∧ u*a+v*c=0 ∧ u*b+v*d=0

theorem rankTwo {u v a b c d : Int}
    (h : a*d≠b*c) (e : u*a+v*c=0) (f : u*b+v*d=0) : u=0 := by
  have p := congrArg (fun x => x*d) e
  have q := congrArg (fun x => x*c) f
  have r : u*(a*d-b*c)=0 := by
    simp only [Int.add_mul,Int.mul_assoc,Int.zero_mul,Int.mul_comm d c] at p q
    rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp r with s|s
  · exact s
  exact (h (by omega)).elim

private def good : List Int → Bool
  | [a,b,c,d] => decide (a*d≠b*c)
  | _ => false

theorem coefficientsOK : good coefficients=true := by decide +kernel

theorem noCancellation (u v : Int) (p : 0<u) : ¬dependent u v coefficients := by
  rintro ⟨a,b,c,d,e,g,h⟩
  have q := coefficientsOK
  rw [e] at q
  have t : a*d≠b*c := of_decide_eq_true q
  exact (Int.ne_of_gt p) (rankTwo t g h)

/-- Equality of two conjugate values is preserved by the group.
If any two values differ, each of the eight values is distinct. -/
theorem separates {G : Family} (g : Action G)
    (v : ∃ w, stabilizes G w) {α : Type} {z : Point → α}
    (compat : ∀ f, G f → ∀ i j, z i=z j → z (f i)=z (f j))
    (nonconstant : ∃ a b, z a≠z b) :
    ∀ i j, z i=z j → i=j := by
  intro i j h
  by_cases r : i=j
  · exact r
  obtain ⟨w,hw⟩ := v
  have fixed (k : Point) : z i=z k := by
    by_cases p : k=i
    · rw [p]
    obtain ⟨f,t,x,y⟩ := fixesAll g hw i j k (Ne.symm r) p
    have e := compat f t i j h
    rwa [x,y] at e
  obtain ⟨a,b,ne⟩ := nonconstant
  exact (ne ((fixed a).symm.trans (fixed b))).elim

#print axioms rankTwo
#print axioms coefficientsOK
#print axioms noCancellation
#print axioms separates
end OcticGroup
end TripleSearch

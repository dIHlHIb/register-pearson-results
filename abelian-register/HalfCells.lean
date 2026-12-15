import HalfDistance
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

open Classical

/-- These tests inspect at most four or ten cells of a row table.
    They do not compare entries outside the byte alphabet. -/
def Match (g : Row) (i : Nat) :=
  (g.m i-g.m 0)%1024=short.m i ∧ g.bit i=g.bit 0

def FourCells (g : Row) := Match g 0 ∧ Match g 50 ∧ Match g 204 ∧ Match g 255
def TenCells (g : Row) := FourCells g ∧ Match g 51 ∧ Match g 101 ∧ Match g 102 ∧
  Match g 152 ∧ Match g 153 ∧ Match g 203

theorem pinFrom {a : Int} (u : Match f i) (v : Match f j) (hi : i≤255) (hj : j≤255)
    (l : (i:Int)≤51*a) (r : 51*(1+a)≤(j:Int)+(4-a+3)/4)
    (e : short.m i=a) (g : short.m j=a) : Pin f a := by
  unfold Match at u v
  exact ⟨i,j,(f.m i-f.m 0)/1024,(f.m j-f.m 0)/1024,hi,hj,l,r,by omega,by omega,u.2,v.2⟩

theorem fourEnds (h : FourCells f) : Ends f := by
  obtain ⟨a,b,c,d⟩ := h
  constructor
  · apply pinFrom a b <;> decide
  apply pinFrom c d <;> decide

theorem tenFive (h : TenCells f) : Five f := by
  obtain ⟨q,a,b,c,d,e,r⟩ := h
  intro x l u
  have alt : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  rcases alt with rfl|rfl|rfl|rfl|rfl
  · exact (fourEnds q).1
  · apply pinFrom a b <;> decide
  · apply pinFrom c d <;> decide
  · apply pinFrom e r <;> decide
  exact (fourEnds q).2

theorem fewer {P Q : Row → Prop} (imp : ∀ f,P f → Q f) (s : List Row) :
    missing Q s≤missing P s := by
  induction s with
  | nil => simp [missing]
  | cons f s ih =>
    have := imp f
    simp only [missing];split <;> split <;> first | omega | contradiction | solve_by_elim

theorem countNone {P : Row → Prop} (h : ∀ f∈s, ¬P f) : missing P s=s.length := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    rw [missing,if_neg (h f (by simp)),ih (fun g m => h g (by simp [m]))];rfl

theorem distance {dec : Decoder} (n : s.length=254) (ok : Fits (f::g::s) dec D)
    (better : D≤6526) :
    (∀ r∈s, ¬TenCells r) ∨ 127≤missing FourCells s := by
  rcases pinDichotomy (by simp [n]) ok better with a|a
  · exact .inl (fun r h p => a r (by simp [h]) (tenFive p))
  have := fewer (P:=FourCells) (Q:=Ends) (fun _ => fourEnds) s
  rw [missing,missing] at a
  right;split at a <;> split at a <;> omega

theorem atLeast127 {dec : Decoder} (n : s.length=254) (ok : Fits (f::g::s) dec D)
    (better : D≤6526) : 127≤missing TenCells s := by
  rcases distance n ok better with a|a
  · rw [countNone a,n];decide
  have := fewer (P:=TenCells) (Q:=FourCells) (fun _ r => r.1) s
  omega
#print axioms tenFive
#print axioms distance
#print axioms atLeast127
end RegisterLimit.Readout

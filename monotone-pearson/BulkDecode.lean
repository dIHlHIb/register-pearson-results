import BulkPeriod
namespace TripleSearch

namespace Bulk

/-- The first three probes are 0,1,2. The fourth probe is either
site 3 or site 4. None requests the last site as a fifth probe. -/
def ask (a b c : Bool) : Nat := if b=c ∧ a≠b then 4 else 3

abbrev Tile := Bool × Bool × Bool × Bool

def choose (a b c q : Bool) : Option Tile :=
  if b≠c then some (a,b,c,q)
  else if a=b then
    if q=b then none else some (a,b,c,q)
  else if q=a then some (a,b,c,b) else none

def probe (x : Stream) :=
  choose (x 0) (x 1) (x 2) (x (ask (x 0) (x 1) (x 2)))

theorem constantPlan (x : Stream) (hc : x 2=x 1) (hd : x 3=x 1) (he : x 4=x 1) :
    probe x = none := by
  unfold probe
  rw [hc]
  unfold ask
  by_cases h : x 0=x 1
  · simp [choose,h,hd]
  · simp [choose,h,he,Ne.symm h]

theorem periodPlan (x : Stream)
    (kind : mainClass (x 0) (x 1) (x 2) (x 3)=true) (next : x 4=x 0) :
    probe x = some (x 0,x 1,x 2,x 3) := by
  have step (a b c d : Bool) : mainClass a b c d=true →
      choose a b c (if b=c ∧ a≠b then a else d) = some (a,b,c,d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  unfold probe ask
  rw [apply_ite x, next]
  exact step _ _ _ _ kind

def tileAt (t : Tile) (i : Nat) :=
  if i%4=0 then t.1 else if i%4=1 then t.2.1 else if i%4=2 then t.2.2.1 else t.2.2.2

def recover (x : Stream) (n i : Nat) : Bool :=
  match probe x with
  | some t => tileAt t i
  | none => if i=0 then x 0 else if i=n+6 then x (n+6) else x 1

theorem remainder (x : Stream) (n : Nat) (period : ∀ j, j≤n+2 → x (j+4)=x j)
    (i : Nat) (hi : i≤n+6) : x i=x (i%4) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases r : i<4
    · rw [Nat.mod_eq_of_lt r]
    · have e := period (i-4) (by omega)
      rw [Nat.sub_add_cancel (show 4≤i by omega)] at e
      rw [e,ih (i-4) (by omega) (by omega),show (i-4)%4=i%4 by omega]

/-- n+7 starts. All outputs depend on the same adaptive set of at
most five queries, independent of the output index. -/
theorem decode {x : Stream} {n : Nat} (h : valid x n) (i : Nat)
    (hi : i≤n+6) : recover x n i=x i := by
  unfold recover
  cases s : event x 0 with
  | true =>
    have c := constantCase h s
    rw [constantPlan x (c 1 (by omega)) (c 2 (by omega)) (c 3 (by omega))]
    dsimp only
    split
    · exact congrArg x (by omega)
    · split
      · exact congrArg x (by omega)
      · exact (c (i-1) (by omega)).symm.trans (congrArg x (by omega))
  | false =>
    obtain ⟨kind,p⟩ := periodicCase h s
    rw [periodPlan x kind (p 0 (Nat.zero_le _))]
    dsimp only [tileAt]
    rw [remainder x n p i hi]
    split <;> try split <;> try split
    all_goals exact congrArg x (by omega)

#print axioms constantPlan
#print axioms periodPlan
#print axioms remainder
#print axioms decode
end Bulk
end TripleSearch

import CutPairs
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Buffer (s : List Row) :=
  ∀ d : Int, 4-(s.length:Int)≤d → d≤4*(s.length:Int) →
    Offer s d false (if d≤(s.length:Int)-4 then 51*(s.length:Int)+52*d else 51*(s.length:Int)+50*d)

theorem Bank.buffer (p : Bank s) (l : 8≤s.length) : ∃ b, Buffer (s.map (shear b)) := by
  cases p with
  | nil => contradiction
  | @cons f g s a b =>
    obtain ⟨r,m,j⟩ := a.odd
    refine ⟨r,?_⟩
    intro d lo hi
    rw [List.length_map] at *
    by_cases w : d%2=0
    · have z := ((Bank.cons a b).even (d:=d) (by omega) hi w).shear r
      rw [show wire r d=false by simp [wire,w],Bool.xor_false] at z
      apply z.down
      split <;> split <;> omega
    have tr {v : Int} (h : Offer (f::g::s) d r v) :
        Offer ((f::g::s).map (shear r)) d false v := by
      have z := h.shear r
      rw [show wire r d=r by simp [wire,show d%2=1 by omega],Bool.xor_self] at z
      exact z
    apply tr
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at *
    by_cases k : d≤4*(s.length:Int)+1
    · have z := m.add (b.even (d:=d-1) (by omega) (by omega) (by omega))
      rw [show 1+(d-1)=d by omega,Bool.xor_false] at z
      apply z.down
      split <;> split <;> omega
    have z := j.add (b.even (d:=d-7) (by omega) (by omega) (by omega))
    rw [show 7+(d-7)=d by omega,Bool.xor_false] at z
    apply z.down
    split <;> split <;> omega

#print axioms Bank.buffer
end RegisterLimit.Readout.Cut

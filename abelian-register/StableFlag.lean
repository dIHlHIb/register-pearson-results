import StableAlign
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def markBit (b : Bool) (f : Row) (i : Nat) (Q : Nat) :=
  xor (xor (f.bit i) (f.bit 0)) (wire b (grade Q f i))

def offBy (Q : Nat) (a : Int) (f : Row) (i : Nat) :=
  f.m i-f.m 0-grade Q f i*a

theorem Ruler.unmarked (r : Ruler Q a b s) (p : Within [f] s) (g : Graded Q f)
    (l : i≤255) (v : markBit b f i Q=false) : (16*(Q:Int)) ∣ offBy Q a f i := by
  have u := g.1.arc r.cal.big l
  have x := Offset.single (j:=0) f l (by decide)
  have eq : xor (f.bit i) (f.bit 0)=wire b (grade Q f i) := by
    unfold markBit at v
    revert v;cases xor (f.bit i) (f.bit 0) <;> cases wire b (grade Q f i) <;> decide
  rw [eq] at x
  exact congrDiff.mp (r.correct p (by simp) x (by omega) (by omega) u.1)

theorem Ruler.marked (r : Ruler Q a b s) (p : Within [f,g] s) (u : Graded Q f)
    (v : Graded Q g) (l : i≤255) (k : j≤255)
    (h : markBit b f i Q=true) (w : markBit b g j Q=true) :
    (16*(Q:Int)) ∣ offBy Q a f i-offBy Q a g j ∧
    (16*(Q:Int)) ∣ offBy Q a f i+offBy Q a g j := by
  have X := Offset.single (j:=0) f l (by decide)
  have Y := Offset.single (j:=0) g k (by decide)
  obtain ⟨F,m,n⟩ := u.1.arc r.cal.big l
  obtain ⟨G,e,d⟩ := v.1.arc r.cal.big k
  have H : xor (xor (f.bit i) (f.bit 0)) (xor (g.bit j) (g.bit 0)) =
      wire b (grade Q f i+grade Q g j) := by
    rw [wireAdd];unfold markBit at h w
    revert h w
    cases xor (f.bit i) (f.bit 0) <;> cases wire b (grade Q f i) <;>
      cases xor (g.bit j) (g.bit 0) <;> cases wire b (grade Q g j) <;> decide
  constructor
  · have z := X.add Y.rev
    have K : wire b (grade Q f i+grade Q g j)=wire b (grade Q f i+ -grade Q g j) := by
      unfold wire;split <;> split <;> first | omega | rfl
    rw [H,K] at z
    have R := congrDiff.mp (r.correct p (by simp) z (by omega) (by omega)
      (congrPlus F (congrMinus G)))
    rw [Int.add_mul,Int.neg_mul] at R
    unfold offBy
    obtain ⟨z,r⟩ := R;exact ⟨z,by omega⟩
  have z := X.add Y
  rw [H] at z
  have R := congrDiff.mp (r.correct p (by simp) z (by omega) (by omega) (congrPlus F G))
  rw [Int.add_mul] at R
  unfold offBy
  obtain ⟨z,r⟩ := R;exact ⟨z,by omega⟩

#print axioms Ruler.marked
end RegisterLimit.Readout

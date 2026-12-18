import StableCoordinates
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

open Classical
theorem Large.count {P : Row → Prop} (v : Large s n P) :
    n+missing P s≤s.length := by
  obtain ⟨t,⟨u,m⟩,l,p⟩ := v
  have size := m.length_eq
  rw [List.length_append] at size
  rw [←tally (P:=P) m]
  have u' (s : List Row) : missing P s≤s.length := by
    induction s with
    | nil => simp [missing]
    | cons f s ih => rw [missing,List.length_cons];split <;> omega
  have z (t : List Row) (w : ∀ f∈t, P f) : missing P (t++u)=missing P u := by
    induction t with
    | nil => rfl
    | cons f t ih =>
      rw [List.cons_append,missing,ih (fun _ v => w _ (by simp [v]))]
      simp [w f (by simp)]
  rw [z t p];have := u' u;omega

theorem Large.back {P : Row → Prop} (f : Row → Row) (p : Large (s.map f) n P) :
    Large s n (fun g => P (f g)) := by
  have a := p.count
  have e (s : List Row) : missing P (s.map f)=missing (fun g => P (f g)) s := by
    induction s with
    | nil => rfl
    | cons g s ih => rw [List.map_cons,missing,missing,ih]
  rw [e,List.length_map] at a
  exact Large.obtainMany a

/-- A common change of output coordinates: multiply the main field by a
    unit and optionally add a half-turn controlled by the bit. Subtract
    the image of input zero separately for each row. -/
def projected (Q : Nat) (r w : Int) (f : Row) (i : Nat) : Int :=
  ((f.m i-f.m 0)*r+(if xor (f.bit i) (f.bit 0) then w else 0))%(16*(Q:Int))

theorem invertOdd (h : (a*r)%(16*(Q:Int))=1) : r%2=1 := by
  have m := Int.emod_emod_of_dvd (a*r) (show (2:Int) ∣ 16*(Q:Int) from ⟨8*Q,by omega⟩)
  rw [h,Int.mul_emod a r 2] at m
  by_cases z : r%2=0
  · rw [z,Int.mul_zero] at m;omega
  omega

theorem projectEq {v : Int} (h : Graded Q (scaleTable r f)) (big : 128≤Q)
    (p : OnAxis Q a b w (scaleTable r f)) (z : 16*(Q:Int) ∣ w+w)
    (j : ((a+if b then w else 0)*v)%(16*(Q:Int))=1) (l : i≤255) :
    projected Q (r*v) (-(w*v)) f i=grade Q (scaleTable r f) i := by
  have t := p.expand z l
  let c := grade Q (scaleTable r f) i
  let m := 16*(Q:Int)
  let B := a+if b then w else 0
  let F := xor (f.bit i) (f.bit 0)
  change (r*f.m i-r*f.m 0)%m=(c*B+(if F then w else 0))%m at t
  have eq : ((r*f.m i-r*f.m 0)*v)%m=((c*B+(if F then w else 0))*v)%m := by
    rw [Int.mul_emod,t,←Int.mul_emod]
  have U := congrPlus eq (show (if F then -(w*v) else 0)%m=_ from rfl)
  have E : (if F then w else 0)*v+(if F then -(w*v) else 0)=0 := by cases F <;> simp [Int.add_right_neg]
  rw [Int.add_mul (c*B),Int.add_assoc _ ((if F then w else 0)*v),E,Int.add_zero,
    Int.mul_assoc c B,Int.mul_emod c (B*v),show B*v%m=1 from j,Int.mul_one,Int.emod_emod,
    ←Int.mul_sub,Int.mul_comm r,Int.mul_assoc] at U
  have y := h.bounds big l
  exact U.trans (Int.emod_eq_of_lt y.1 (by unfold c m;omega))

#print axioms projectEq
end RegisterLimit.Readout

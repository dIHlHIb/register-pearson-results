import StableUnit
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem anchorSteps (l : t.length=n) (v : ∀ f∈t, Anchor Q a b f) :
    ∃ x, Offset t x (wire b n) ∧ x%(16*(Q:Int))=((n:Int)*a)%(16*(Q:Int)) := by
  subst n
  induction t with
  | nil => exact ⟨0,⟨_,_,_,_,_,_,.nil,.nil,rfl,by simp [wire]⟩,by simp⟩
  | cons f t ih =>
    obtain ⟨x,p,e⟩ := v f (by simp)
    obtain ⟨y,q,r⟩ := ih (fun _ h => v _ (by simp [h]))
    refine ⟨x+y,?_,?_⟩
    · rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_comm (t.length:Int) 1,wireAdd]
      simpa only [wire,show (1:Int)%2=1 by decide,if_true] using p.add q
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_comm (t.length:Int) 1,Int.add_mul,Int.one_mul]
    exact congrPlus e r

structure Ruler (Q : Nat) (a : Int) (b : Bool) (s : List Row) : Prop where
  cal : Calibrated Q s
  base : a%(2*(Q:Int))=1
  many : Large s 10 (Anchor Q a b)

theorem Ruler.positive (r : Ruler Q a b s) (p : Within t s) (len : t.length≤2)
    (low : Offset t x (wire b d)) (l : 0≤d) (e : d≤8)
    (m : x%(2*(Q:Int))=d%(2*(Q:Int))) :
    x%(16*(Q:Int))=(d*a)%(16*(Q:Int)) := by
  obtain ⟨v,k⟩ := p
  obtain ⟨u,⟨z,g⟩,n,o⟩ := r.many.after (k:=d.toNat) k (by omega)
  obtain ⟨y,w,q⟩ := anchorSteps n o
  rw [Int.toNat_of_nonneg l] at w q
  have T : Offset (t++u) (x-y) false := by
    simpa [Int.sub_eq_add_neg] using low.add w.rev
  have P : Within (t++u) s := ⟨z,by rw [List.append_assoc];exact (g.append_left t).trans k⟩
  have A := congrDown q (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
  rw [Int.mul_emod d a,r.base,Int.mul_one,Int.emod_emod] at A
  exact (congrDiff.mpr (Offset.zeroStep r.cal P (by rw [List.length_append];omega) T
    (congrDiff.mp (m.trans A.symm)))).trans q

theorem Ruler.correct (r : Ruler Q a b s) (p : Within t s) (len : t.length≤2)
    (low : Offset t x (wire b d)) (l : -8≤d) (e : d≤8)
    (m : x%(2*(Q:Int))=d%(2*(Q:Int))) :
    x%(16*(Q:Int))=(d*a)%(16*(Q:Int)) := by
  by_cases k : 0≤d
  · exact r.positive p len low k e m
  have w : wire b d=wire b (-d) := by unfold wire;split <;> split <;> first | omega | rfl
  rw [w] at low
  have q := congrMinus (r.positive p len low.rev (by omega) (by omega) (congrMinus m))
  rwa [Int.neg_mul,Int.neg_neg,Int.neg_neg] at q

#print axioms Ruler.correct
end RegisterLimit.Readout

import ShapeLaw
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


inductive Stack : List Row → Bool → Prop
  | nil : Stack [] false
  | cons {f : Row} {b : Bool} {s : List Row} {c : Bool} : Stock f b → Stack s c → Stack (f::s) (xor b c)

theorem Stack.base (p : Stack s b) : Bid s 0 b (51*(s.length:Int)) := by
  induction p with
  | nil => exact Bid.nil
  | @cons f b s c a _ ih =>
    have v := a.zero.add ih
    rw [List.length_cons,show 51*((s.length+1:Nat):Int)=51+51*(s.length : Int) by
      simp [Int.mul_add,Int.add_comm]]
    exact v

theorem Stock.dual {g : Row} (h : Stock f b) (k : Stock g c) :
    Bid [f,g] 2 (xor b c) 204 := by
  rcases h.pair with p|p
  · rcases k.pair with q|q
    · exact p.add q
    exact h.zero.add q
  exact p.add k.zero

theorem Stack.positive {s : List Row} {b : Bool} {d : Int} (p : Stack s b) (l : 0≤d) (u : d≤s.length) :
    Bid s d b (51*(s.length:Int)+51*d-d%2) := by
  by_cases m : d=0
  · rw [m];exact p.base.down (by omega)
  match s with
  | [] => simp at u;omega
  | f::s =>
    cases p with
    | @cons _ b _ c a q =>
      by_cases j : d=1
      · rw [j];exact (a.one.add q.base).down (by rw [List.length_cons];omega)
      match s with
      | [] => simp at u;omega
      | g::t =>
        cases q with
        | @cons _ m _ n k r =>
          simp only [List.length_cons] at u
          have v := (a.dual k).add (Stack.positive r (d:=d-2) (by omega) (by omega))
          rw [show 2+(d-2)=d by omega,Bool.xor_assoc] at v
          exact v.down (by simp only [List.length_cons];omega)
termination_by d.toNat
decreasing_by omega

theorem Stack.negative (p : Stack s b) (l : 0≤d) (u : d≤4*(s.length:Int)) :
    Bid s (-d) b (51*(s.length:Int)-52*d) := by
  induction p generalizing d with
  | nil =>
    simp at u
    rw [show d=0 by omega];exact Bid.nil
  | @cons f b s c a q ih =>
    rw [List.length_cons] at u
    by_cases m : d=0
    · rw [m];exact ((Stack.cons a q).base).down (by omega)
    let i := (min d 4).toNat
    have e : 1≤i ∧ i≤4 ∧ (i:Int)≤d ∧ d-i≤4*(s.length:Int) := by unfold i;omega
    have t := (a.reach i e.1 e.2.1).1.add (ih (d:=d-i) (by omega) (by omega))
    rw [show -(i:Int)+ -(d-i)= -d by omega] at t
    exact t.down (by rw [List.length_cons];omega)

theorem Stack.long (p : Stack s b) (l : 0≤d) (u : d≤4*(s.length:Int)) :
    Bid s d b (51*(s.length:Int)+38*d-165) := by
  induction p generalizing d with
  | nil =>
    simp at u
    rw [show d=0 by omega];exact Bid.nil.down (by simp)
  | @cons f b s c a q ih =>
    rw [List.length_cons] at u
    by_cases m : d=0
    · rw [m];exact ((Stack.cons a q).base).down (by omega)
    by_cases j : d≤3
    · have t := (a.reach d.toNat (by omega) (by omega)).2.add q.base
      rw [show (d.toNat:Int)+0=d by omega] at t
      exact t.down (by rw [List.length_cons];omega)
    have t := a.full.add (ih (d:=d-4) (by omega) (by omega))
    rw [show 4+(d-4)=d by omega] at t
    exact t.down (by rw [List.length_cons];omega)

theorem stackBlank (h : ∀ f∈s, Ordered f) : Stack (s.map blank) false := by
  induction s with
  | nil => exact .nil
  | cons f s ih => exact Stack.cons (h f (by simp)).blank (ih (fun _ u => h _ (by simp [u])))


#print axioms Stack.positive
end RegisterLimit.Readout

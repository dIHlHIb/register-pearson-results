import DyadicAlgorithm
import MarginSharp

/-! Arbitrary integer samples, no regularity, no variance lower bound,
    and no user-provided gap. A trial may be rejected for any reason.
    All accepted trials must agree at both endpoints. -/
namespace Adaptive
open DyadicPath DyadicAlgorithm
open BucketReconstruct (events interior)
open CorrelationKernel (Seq conv)
open BlockError (total cov)
open MarginRaw (shift energy accepted)
open MarginRows (rev dot)

def answer (x y : Seq) (W i : Nat) (p q : Int) : Bool :=
  decide (0<energy x y W i) && accepted x y W p q i

def trial (x y : Seq) (W n i : Nat) (b : Plan) (d : Nat) (p q : Int) : Option Bool :=
  if 0<energy x y W i then
    let t := endpoints x y W n i b d p q
    if t.1=t.2 then some t.1 else none
  else some false

theorem agree {x y : Seq} {W n i d : Nat} {b : Plan} {p q : Int} {v : Bool}
    (wp : 0<W) (hi : i≤n) (ok : b.Valid d) (slots : Slots b d)
    (yes : trial x y W n i b d p q=some v) :
    v=answer x y W i p q := by
  unfold trial at yes
  unfold answer
  split at yes
  · rename_i live
    rw [decide_eq_true live,Bool.true_and]
    have bound := DyadicPath.convolution x (rev W y) (W-1+i) (n+W+1) (n+W+1)
      (n+W) W b d (by omega) (by omega) ok
    have cent : DyadicTerminal.centered W (conv x (rev W y) (W-1+i))
        (total W (shift x i)) (total W y)=cov W (shift x i) y := by
      rw [dot x y W i wp]
      rfl
    have est := DyadicTerminal.propagate (W:=W) (total W (shift x i)) (total W y) bound
    rw [cent] at est
    simp only [endpoints,budgetProductEq _ _ _ _ _ slots,dotProductEq _ _ _ _ _ _ _ _ _ slots] at yes
    split at yes
    · rename_i same
      have out := GridGate.confidence (x:=cov W (shift x i) (shift x i)) (y:=cov W y y)
        (p:=p) (q:=q) (by decide : 0<6) est same
      exact (Option.some.inj yes).symm.trans out
    contradiction
  · rename_i dead
    rw [decide_eq_false dead,Bool.false_and]
    exact (Option.some.inj yes).symm

abbrev Report := Plan × Nat

def seek (x y : Seq) (W n i : Nat) (p q : Int) : List Report → Bool
  | [] => answer x y W i p q
  | (b,d)::l => (trial x y W n i b d p q).getD (seek x y W n i p q l)

def Legal (l : List Report) :=
  ∀ r∈l, r.1.Valid r.2 ∧ Slots r.1 r.2

theorem decideWindow {x y : Seq} {W n i : Nat} {p q : Int} {l : List Report}
    (wp : 0<W) (hi : i≤n) (ok : Legal l) :
    seek x y W n i p q l=answer x y W i p q := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨b,d⟩ := r
    rw [seek]
    cases eq : trial x y W n i b d p q with
    | none => exact ih (fun r hr => ok r (by simp [hr]))
    | some v =>
      have z := ok (b,d) (by simp)
      exact agree wp hi z.1 z.2 eq

theorem all (x y : Seq) (W n : Nat) (p q : Int) (f : Nat → List Report)
    (wp : 0<W) (ok : ∀ i, i≤n → Legal (f i)) :
    (List.range (n+1)).map (fun i => seek x y W n i p q (f i))=
    (List.range (n+1)).map (fun i => answer x y W i p q) := by
  apply List.map_congr_left
  intro i hi
  have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
  exact decideWindow wp le (ok i le)

#print axioms agree
#print axioms decideWindow
#print axioms all
end Adaptive

import SharpWitness
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

private theorem sumCat (l r : List Nat) : (l++r).sum=l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem witness (e : G) (ns : List Nat) (len : 2≤ns.length)
    (long : ∀ n ∈ ns, 3≤n) (total : ns.sum+2*ns.length=L+2) (pos : 1≤L)
    (f : Free e L) (ret : mul e (L+1)=0) :
    ∃ l : List (Row G), l.map Row.n=ns ∧ (∀ a ∈ l, Spike e a) ∧ safe l ∧
      (∀ d w, Letters d l w → ¬Free d w) ∧ L+1≤card (reach l) := by
  have fit (n) (hn : n∈ns) : Free e (n+2) := by
    obtain ⟨r,t,rfl⟩ := List.append_of_mem hn
    simp only [sumCat,List.sum_cons,List.length_append,List.length_cons] at len total
    have m : 0<r.sum+t.sum := by
      cases r with
      | cons x r =>
        have := long x (by simp)
        rw [List.sum_cons]; omega
      | nil =>
        cases t with
        | nil => simp at len
        | cons x t =>
          have := long x (by simp)
          rw [List.sum_cons]; omega
    exact fun i g h => f i g (by omega)
  obtain ⟨l,eql,s⟩ := realize e ns long fit
  have n := congrArg List.length eql
  rw [List.length_map] at n
  have c : cost l=L+2 := by unfold cost mass; rw [eql,n,total]
  have eq : mul e (cost l)=e := by rw [c,mulRight e (L+1),ret,zero_add]
  have h := spikeSafe s f (by rw [←c,eq]; exact unit f pos) (.inr c)
  have no : ∀ d w, Letters d l w → ¬Free d w := by
    cases l with
    | nil => simp at n; omega
    | cons a l => exact fun _ _ => spikeNotLift s eq
  refine ⟨l,eql,s,h,no,?_⟩
  apply Nat.le_of_not_lt
  intro p
  have size : 2≤l.length := by omega
  obtain ⟨d,w,u,g,_⟩ := inverse h size (by change _≤cost l; omega)
  exact no _ _ u g

namespace Circle
variable {N : Nat} [NeZero N]
local instance inst (M : Nat) [NeZero M] : Group (Fin M) := RegisterBridge.cyclicGroup M

def step (N : Nat) [NeZero N] := Fin.ofNat' N 1

theorem value (i : Nat) : (mul (step N) i).val=i%N := by
  induction i with
  | zero => simp [mul]
  | succ i ih =>
    change (mul (step N) i.succ).val=_
    rw [mulRight,Fin.val_add,ih]
    unfold step
    rw [Fin.val_ofNat',Nat.mod_add_mod,Nat.add_mod_mod]

theorem circleFree (h : 1≤N) : Free (step N) (N-1) := by
  intro i p q e
  have t := congrArg Fin.val e
  rw [value,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at t
  omega

/-- For each length list the cyclic example covers every group element.
Even a lift without the interval-coverage requirement is impossible. -/
theorem sharp (ns : List Nat) (len : 2≤ns.length) (long : ∀ n ∈ ns, 3≤n)
    (size : ns.sum+2*ns.length=N+1) :
    ∃ l : List (Row (Fin N)), l.map Row.n=ns ∧ (∀ a ∈ l, Spike (step N) a) ∧ safe l ∧
      (∀ d w, Letters d l w → ¬Free d w) ∧ card (reach l)=N ∧ ∀ x, reach l x := by
  have ret : mul (step N) (N-1+1)=0 := by
    apply Fin.ext
    rw [value,show N-1+1=N by omega,Nat.mod_self,Fin.val_zero]
  obtain ⟨l,s,p,h,b,g⟩ := witness (step N) ns len long (by omega) (by omega)
    (circleFree (by omega)) ret
  have univ : card (fun _ : Fin N => True)=N := RegisterBridge.card_univ _
  have sub : ∀ x, reach l x → True := fun _ _ => trivial
  have := mono sub
  exact ⟨l,s,p,h,b,by omega,fun x => exhaust sub (by omega) x trivial⟩
end Circle

#print axioms witness
#print axioms Circle.sharp

end WordSum

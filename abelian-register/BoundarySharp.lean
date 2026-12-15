import BoundaryShape
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- Sharpness in every group containing an element of order greater than
the price, with the complete shape of the sumset specified. -/
theorem sharpAperiodic (e : G) (ns : List Nat) (u : Nat) (pos : 1≤ns.length)
    (long : ∀ n ∈ ns, 3≤n) (size : ns.sum+2*ns.length+2*u=L) (f : Free e L) :
    let p := List.replicate u (mul e 2)
    ∃ l : List (Row G), l.map Row.n=ns ∧ Good p l ∧ joint p l=notch e L ∧
      ¬Periodic (joint p l) ∧ ¬Lift p l ∧ card (joint p l)=L := by
  intro p
  have fit (n) (hn : n∈ns) : Free e (n+2) := by
    have b : n≤ns.sum := by
      clear pos size long
      induction ns with
      | nil => simp at hn
      | cons a r ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hn with h|h
        · omega
        have := ih h
        omega
    exact fun i h g => f i h (by omega)
  obtain ⟨l,s,sp⟩ := realize e ns long fit
  have t := congrArg List.length s
  rw [List.length_map] at t
  have c : cost l+2*u=L := by unfold cost mass; rw [s,t,size]
  have q : price p l=L := by unfold price p; rw [List.length_replicate,c]
  have m := massFloor l
  have big : 3≤L := by unfold cost at c; omega
  have eq : joint p l=notch e L := by unfold p; rw [spikeJoint sp (by omega),c]
  have safe : safe l := spikeSafe sp (L:=L-2) (fun i h t => f i h (by omega))
    (f _ (by omega) (by omega)) (by omega)
  have g : Good p l := by
    refine ⟨validCopies (fun i h b => by rw [mulTimes]; exact f _ (by omega) (by omega)),safe,?_⟩
    unfold p; rw [copies]
    rintro x _ hx ⟨j,hj,rfl⟩ w
    obtain ⟨i,hi,_,rfl⟩ := spikeTotal sp hx
    rw [mulTimes,←mul_add] at w
    by_cases b : 0<i+j*2
    · exact (f _ b (by omega) w).elim
    rw [show i=0 by omega,show j=0 by omega]
    exact ⟨rfl,rfl⟩
  have np : ¬Periodic (joint p l) := by rw [eq]; exact notchAperiodic f big
  have bad : ¬Lift p l := by
    rintro ⟨d,n,m,w,h,_,v⟩
    have r := totalWeights w
    unfold p at r
    rw [repeatTotal,mulTimes,Nat.mul_comm] at r
    apply notchFailure f big (eq.symm.trans v)
    rw [mul_add,lastLetter h sp,←r,←mul_add,c]
  refine ⟨l,s,g,eq,np,bad,Nat.le_antisymm ?_ ?_⟩
  · rw [eq]
    have cut : card (notch e L)+1≤card (ray e L) :=
      inc (by rintro _ ⟨i,h,_,rfl⟩; exact ⟨i,h,rfl⟩) (notchGap f big) ⟨L-1,by omega,rfl⟩
    rw [raySize f] at cut
    omega
  exact Nat.le_of_not_gt (fun h => bad (boundary g (by omega) np))

#print axioms sharpAperiodic

end Mixed
end WordSum

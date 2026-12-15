import MixedInverse
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem repeatTotal (e : G) (u : Nat) : total (List.replicate u e)=mul e u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [List.replicate_succ,total,ih]; rfl

theorem totalWeights (w : Weights d p u) : total p=mul d u := by
  induction w with
  | nil => rfl
  | cons _ z _ ih => rw [total,z,ih,mul_add]

theorem noWeights (sp : ∀ b ∈ a::l, Spike e b)
    (one : mul e (cost (a::l)+2*u)=e)
    (w : Weights d (List.replicate u (mul e 2)) n)
    (h : Letters d (a::l) L) (f : Free d (L+n)) : False := by
  have t := totalWeights w
  rw [repeatTotal,mulTimes,Nat.mul_comm] at t
  have full : mul d (L+n)=e := by rw [mul_add,lastLetter h sp,←t,←mul_add,one]
  cases h with
  | @cons a v m l c _ =>
    obtain ⟨r,z,rfl,inc,p⟩ := c
    have ln := a.long
    have b := inc 0 1 (by omega) (by omega)
    have c := inc 1 2 (by omega) (by omega)
    have q := inc 2 a.n (by omega) (by omega)
    have eq : mul d (r 2-r 1)=e := by
      apply cancelR _ _ (mul d (r 1))
      rw [←mul_add,Nat.sub_add_cancel (by omega),←p 2 (by omega),←p 1 (by omega),
        sp a (by simp) 2 (by omega),sp a (by simp) 1 (by omega),
        show edge a.n 2=3 by unfold edge; (repeat' split) <;> omega,
        show edge a.n 1=2 by unfold edge; (repeat' split) <;> omega]
      rfl
    have := f.inj (Nat.le_refl _) (by omega) (full.trans eq.symm)
    omega

theorem spikeGood (sp : ∀ a ∈ l, Spike e a) (f : Free e L)
    (len : 1≤l.length) (up : 1≤u)
    (size : cost l+2*u=L+2) (one : mul e (L+2)=e) :
    Good (List.replicate u (mul e 2)) l := by
  have := massFloor l
  have eq : 3≤L := by unfold cost at size; omega
  have nz : mul e (L+2)≠0 := by rw [one]; exact unit f (by omega)
  have ff : Free (mul e 2) u := by
    intro j p b
    rw [mulTimes]
    unfold cost at size
    exact f _ (by omega) (by omega)
  refine ⟨validCopies ff,spikeSafe sp f nz (.inl (by omega)),?_⟩
  rw [copies]
  rintro x _ h ⟨j,g,rfl⟩ e
  obtain ⟨i,hi,m,rfl⟩ := spikeTotal sp h
  rw [mulTimes,←mul_add] at e
  by_cases z : i+j*2=L+2
  · rw [z] at e; contradiction
  by_cases p : 0<i+j*2
  · exact (f _ p (by omega) e).elim
  rw [show i=0 by omega,show j=0 by omega]
  exact ⟨rfl,rfl⟩

private theorem leSum {n : Nat} {ns : List Nat} (h : n∈ns) : n≤ns.sum := by
  induction ns with
  | nil => simp at h
  | cons m ns ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|v
    · omega
    have := ih v
    omega

section
variable {N : Nat} [NeZero N]
local instance inst (M : Nat) [NeZero M] : Group (Fin M) := RegisterBridge.cyclicGroup M
open Circle

/-- A matching example for every list with at least one long word and
at least one independently selectable letter. -/
theorem sharp (ns : List Nat) (len : 1≤ns.length) (up : 1≤u)
    (long : ∀ n∈ns, 3≤n) (size : ns.sum+2*ns.length+2*u=N+1) :
    let p := List.replicate u (mul (step N) 2)
    ∃ l : List (Row (Fin N)), l.map Row.n=ns ∧ (∀ a∈l, Spike (step N) a) ∧ Good p l ∧
      (∀ d n m, Weights d p n → Letters d l m → ¬Free d (m+n)) ∧
      card (joint p l)=N ∧ ∀ x, joint p l x := by
  intro p
  have f := circleFree (N:=N) (by omega)
  have fit (n) (hn : n∈ns) : Free (step N) (n+2) := by
    have q := leSum hn
    exact fun i g h => f i g (by omega)
  obtain ⟨l,eql,s⟩ := realize (step N) ns long fit
  have n := congrArg List.length eql
  rw [List.length_map] at n
  have c : cost l+2*u=N-1+2 := by unfold cost mass; rw [eql,n,size]; omega
  have one : mul (step N) (N-1+2)=step N := by
    have ret : mul (step N) (N-1+1)=0 := by
      apply Fin.ext
      rw [value,show N-1+1=N by omega,Nat.mod_self,Fin.val_zero]
    rw [mulRight _ (N-1+1),ret,zero_add]
  have g := spikeGood s f (by omega) up c one
  have no : ∀ d n m, Weights d p n → Letters d l m → ¬Free d (m+n) := by
    cases l with
    | nil => simp at n; omega
    | cons a l => exact fun _ _ _ w h => noWeights s (c ▸ one) w h
  have low : N≤card (joint p l) := by
    apply Nat.le_of_not_gt
    intro z
    have sm : card (joint p l)+2≤price p l := by
      unfold price; rw [show p.length=u from List.length_replicate]; omega
    obtain ⟨d,v,m,w,h,t,_⟩ := inverse g sm
    exact no _ _ _ w h t
  have univ : card (fun _ : Fin N => True)=N := RegisterBridge.card_univ _
  have sub : ∀ x, joint p l x → True := fun _ _ => trivial
  have := mono sub
  exact ⟨l,eql,s,g,no,by omega,fun x => exhaust sub (by omega) x trivial⟩

#print axioms sharp
end

end Mixed
end WordSum

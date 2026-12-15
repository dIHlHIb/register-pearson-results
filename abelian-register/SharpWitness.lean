import SharpInverse
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

/-- Prefix weights for 2, then n-2 ones, then 2. -/
def edge (n i : Nat) : Nat := if i=0 then 0 else if i=n then n+2 else i+1
def Spike (e : G) (a : Row G) := ∀ i, i≤a.n → a.p i=mul e (edge a.n i)

theorem edgeGap (h : i<j) (q : j≤n) :
    edge n i<edge n j ∧ edge n j≤n+2 ∧
    (edge n j-edge n i≤n ∨ edge n j-edge n i=n+2) := by
  unfold edge; (repeat' split) <;> omega

theorem realize (e : G) (ns : List Nat) (long : ∀ n ∈ ns, 3≤n)
    (fit : ∀ n ∈ ns, Free e (n+2)) :
    ∃ l : List (Row G), l.map Row.n=ns ∧ ∀ a ∈ l, Spike e a := by
  induction ns with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons n ns ih =>
    obtain ⟨l,rfl,sp⟩ := ih (fun j h => long j (by simp [h])) (fun j h => fit j (by simp [h]))
    have f := fit n (by simp)
    let a : Row G := ⟨n,long n (by simp),fun i => mul e (edge n i),rfl,by
      intro i j ij u eq
      have t := edgeGap ij u
      have r := f.inj (i:=edge n i) (j:=edge n j) (by omega) (by omega) eq
      omega⟩
    refine ⟨a::l,rfl,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ _ => rfl
    exact sp _ h

theorem spikeBound (s : Spike e a) {x : G} (h : a.set x) :
    ∃ i, (i≤a.n ∨ i=a.n+2) ∧ x=mul e i := by
  rcases h with rfl|⟨i,j,ij,u,h⟩
  · exact ⟨0,.inl (Nat.zero_le _),rfl⟩
  have t := edgeGap ij u
  refine ⟨_,t.2.2,?_⟩
  apply cancelR _ _ (a.p i)
  rw [←h,s j u,s i (by omega),←mul_add,Nat.sub_add_cancel (by omega)]

theorem spikeTotal (s : ∀ a ∈ l, Spike e a) {x : G} (h : reach l x) :
    ∃ i, i≤cost l ∧ i+1≠cost l ∧ x=mul e i := by
  induction l generalizing x with
  | nil => exact ⟨0,by simp,by simp,h⟩
  | cons a t ih =>
    obtain ⟨u,v,b,q,rfl⟩ := h
    obtain ⟨i,p,rfl⟩ := spikeBound (s a (by simp)) b
    obtain ⟨j,r,z,rfl⟩ := ih (fun y hy => s y (by simp [hy])) q
    rw [costCons]
    exact ⟨i+j,by omega,by omega,(mul_add _ _ _).symm⟩

theorem spikeSafe (s : ∀ a ∈ l, Spike e a) (f : Free e L) (nz : mul e (L+2)≠0)
    (size : cost l≤L ∨ cost l=L+2) : safe l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rw [costCons] at size
    have rest : ∀ a ∈ t, Spike e a := fun b h => s b (by simp [h])
    refine ⟨ih rest (.inl (by omega)),?_⟩
    intro x y hx hy eq
    obtain ⟨i,p,rfl⟩ := spikeBound (s a (by simp)) hx
    obtain ⟨j,r,z,rfl⟩ := spikeTotal rest hy
    rw [←mul_add] at eq
    by_cases u : i+j=L+2
    · rw [u] at eq; contradiction
    by_cases v : 0<i+j
    · exact (f (i+j) v (by omega) eq).elim
    rw [show i=0 by omega,show j=0 by omega]
    exact ⟨rfl,rfl⟩

theorem lastLetter (h : Letters d l L) (sp : ∀ a ∈ l, Spike e a) :
    mul d L=mul e (cost l) := by
  induction h with
  | nil => rfl
  | @cons a n m l c _ ih =>
    obtain ⟨u,_,rfl,_,p⟩ := c
    have ln := a.long
    rw [mul_add,←p _ (by omega),sp a (by simp) _ (by omega),costCons,mul_add e,
      show edge a.n a.n=a.n+2 by simp [edge,show a.n≠0 by omega],
      ih (fun b h => sp b (by simp [h]))]

theorem spikeNotLift (s : ∀ b ∈ a::l, Spike e b) (oneStep : mul e (cost (a::l))=e)
    (h : Letters d (a::l) L) (f : Free d L) : False := by
  have total := (lastLetter h s).trans oneStep
  cases h with
  | @cons a n m l c t =>
    obtain ⟨u,z,rfl,inc,p⟩ := c
    have ln := a.long
    have v := inc 0 1 (by omega) (by omega)
    have w := inc 1 2 (by omega) (by omega)
    have r := inc 2 a.n (by omega) (by omega)
    have eq : mul d (u 2-u 1)=e := by
      apply cancelR _ _ (mul d (u 1))
      rw [←mul_add,Nat.sub_add_cancel (by omega),←p 2 (by omega),←p 1 (by omega),
        s a (by simp) 2 (by omega),s a (by simp) 1 (by omega),
        show edge a.n 2=3 by unfold edge; (repeat' split) <;> omega,
        show edge a.n 1=2 by unfold edge; (repeat' split) <;> omega]
      rfl
    have := f.inj (Nat.le_refl _) (by omega) (total.trans eq.symm)
    omega

#print axioms spikeSafe
#print axioms spikeNotLift

end WordSum

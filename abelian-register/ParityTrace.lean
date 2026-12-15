import MidIndex
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

variable {F : G → Bool} {H : Type} [Group H] {m : Nat}

def diff (g : G) (F : G → Bool) (x : G) := xor (F x) (F (g+x))
def traceX : List G → (G → Bool) → G → Bool
  | [], F => F
  | x::p, F => diff x (traceX p F)

theorem diffMove (x y : G) (F : G → Bool) : diff x (diff y F)=diff y (diff x F) := by
  funext z
  unfold diff
  rw [←add_assoc,add_comm y x,add_assoc]
  cases F z <;> cases F (x+z) <;> cases F (y+z) <;> cases F (x+(y+z)) <;> rfl

theorem traceMove (p : List G) (x : G) (F : G → Bool) :
    traceX p (diff x F)=diff x (traceX p F) := by
  induction p with
  | nil => rfl
  | cons y p ih => rw [traceX,traceX,ih,diffMove]

theorem traceJoin (a b : List G) (F : G → Bool) :
    traceX (a++b) F=traceX a (traceX b F) := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append,traceX,traceX,ih]

theorem traceMiss (h : ∀ y, sums p y → F (y+x)=false) : traceX p F x=false := by
  induction p generalizing x with
  | nil => simpa only [traceX,zero_add] using h 0 (bottom _)
  | cons g p ih =>
    have low := ih (x:=x) (fun y hy => h _ ⟨0,y,WordSum.origin _ _,hy,zero_add _⟩)
    have high := ih (x:=g+x) (fun y hy => by
      rw [←add_assoc,add_comm y g];exact h _ ⟨g,y,WordSum.Mixed.single _,hy,rfl⟩)
    rw [traceX,diff,low,high];rfl

theorem traceFree (f : valid p) (one : F 0=true) (rest : ∀ x, x≠0 → F x=false) :
    traceX p F 0=true := by
  induction p with
  | nil => exact one
  | cons x p ih =>
    have nz := WordSum.unit f.1 (by omega)
    have h : traceX p F x=false := by
      apply traceMiss
      intro y hy
      apply rest
      intro z
      rw [add_comm] at z
      exact nz (f.2.2 _ _ (WordSum.Mixed.single _) hy z).1
    rw [traceX,diff,rightZero,ih f.2.1,h];rfl

def ParityCap (G : Type) [Group G] (k : Nat) :=
  ∀ (p : List G) (F : G → Bool) (x : G), traceX p F x=true → p.length≤k

theorem ParityCap.free (h : ParityCap G k) : DavenportLE G (k+1) := by
  classical
  intro p f
  have t := traceFree (F:=fun x => decide (x=0)) f (by simp) (by intro x ne;simp [ne])
  exact Nat.lt_succ_of_le (h _ _ _ t)
#print axioms ParityCap.free


theorem traceReduce (S : G → Prop)
    (sees : ∀ (f : G → Bool) g x, diff g f x=true → ∃ u v, S u ∧ diff u f v=true)
    (t : traceX p F x=true) :
    ∃ a y, a.length=p.length ∧ (∀ u∈a, S u) ∧ traceX a F y=true := by
  induction p generalizing x F with
  | nil => exact ⟨[],x,rfl,by simp,t⟩
  | cons g p ih =>
    obtain ⟨u,v,s,j⟩ := sees _ _ _ (show diff g (traceX p F) x=true from t)
    rw [←traceMove] at j
    obtain ⟨a,y,e,m,z⟩ := ih j
    rw [traceMove] at z
    refine ⟨u::a,y,by simp [e],?_,z⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact s
    exact m _ h

theorem xorEqual (a b : Bool) (h : xor a b ≠ true) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem stepSees (gen : ∀ y, ∃ n, y=mul g n)
    (f : G → Bool) (d x : G) (h : diff d f x=true) :
    ∃ u v, u=g ∧ diff u f v=true := by
  apply Classical.byContradiction
  intro bad
  have flat (z) : f z=f (g+z) := xorEqual _ _ (fun t => bad ⟨g,z,rfl,t⟩)
  have eq (n : Nat) : f (mul g n+x)=f x := by
    induction n with
    | zero => rw [mul,zero_add]
    | succ n ih => rw [mul,add_assoc,←flat,ih]
  obtain ⟨n,rfl⟩ := gen d
  rw [diff,eq] at h
  simp at h

omit [Group G] in
theorem repPlus (x : G) (n m : Nat) :
    List.replicate (n+m) x=List.replicate n x++List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem twiceTrace (g : G) (b : Nat) (F : G → Bool) :
    traceX (List.replicate (2^b) g) F=diff (mul g (2^b)) F := by
  induction b generalizing F with
  | zero => simp [traceX,mul,rightZero]
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_two,repPlus,traceJoin,ih,ih,mul_add]
    funext x
    unfold diff
    rw [add_assoc]
    cases F x <;> cases F (mul g (2^b)+x) <;> cases F (mul g (2^b)+(mul g (2^b)+x)) <;> rfl
#print axioms twiceTrace


theorem parityCycle {b : Nat} (gen : ∀ y, ∃ n, y=mul g n) (kill : mul g (2^b)=0) :
    ParityCap G (2^b-1) := by
  intro p f x t
  obtain ⟨a,y,len,only,v⟩ := traceReduce (fun u => u=g) (stepSees gen) t
  have e : a=List.replicate a.length g := by
    clear v len
    induction a with
    | nil => rfl
    | cons u l ih =>
      rw [List.length_cons,List.replicate_succ,←ih (fun z h => only z (by simp [h])),only u (by simp)]
  by_cases j : 2^b≤a.length
  · have eq : a=List.replicate (2^b) g++List.replicate (a.length-2^b) g := by
      rw [←repPlus,Nat.add_sub_of_le j];exact e
    rw [eq,traceJoin,twiceTrace,kill,diff,zero_add] at v
    simp at v
  omega
#print axioms parityCycle

end RegisterLimit

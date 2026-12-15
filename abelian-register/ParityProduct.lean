import ParityTrace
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

local instance links (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H
variable {w : List (G×H)} {z : G×H} {Q : G×H → Bool}

def axisPair (z : G×H) := z.1=0 ∨ z.2=0

theorem axisSees (f : G×H → Bool) (d x : G×H) (h : diff d f x=true) :
    ∃ u v, axisPair u ∧ diff u f v=true := by
  let u : G×H := (d.1,0)
  let v : G×H := (0,d.2)
  have a : v+(u+x)=d+x := by
    rw [←add_assoc,show v+u=d from Prod.ext (zero_add _) (rightZero _)]
  by_cases j : diff u f x=true
  · exact ⟨u,x,.inr rfl,j⟩
  have e := xorEqual _ _ j
  exact ⟨v,u+x,.inl rfl,by rw [diff,a,←e];exact h⟩

theorem separateAxes (h : ∀ u∈w, axisPair u) (t : traceX w Q z=true) :
    ∃ (a : List G) (b : List H), a.length+b.length=w.length ∧
      traceX (a.map (fun g => (g,(0:H)))) (traceX (b.map (fun y => ((0:G),y))) Q) z=true := by
  induction w generalizing Q with
  | nil => exact ⟨[],[],rfl,t⟩
  | cons u w ih =>
    rw [traceX,←traceMove] at t
    obtain ⟨a,b,e,v⟩ := ih (fun x hx => h x (by simp [hx])) t
    rcases h u (by simp) with l|r
    · refine ⟨a,u.2::b,by rw [List.length_cons,List.length_cons];omega,?_⟩
      rw [List.map_cons,traceX,←traceMove,show ((0:G),u.2)=u from Prod.ext l.symm rfl]
      exact v
    refine ⟨u.1::a,b,by rw [List.length_cons,List.length_cons];omega,?_⟩
    rw [List.map_cons,traceX,←traceMove,←traceMove,show (u.1,(0:H))=u from Prod.ext rfl r.symm]
    exact v


theorem traceLeft (a : List G) (Q : G×H → Bool) (x : G) (y : H) :
    traceX (a.map (fun g => (g,(0:H)))) Q (x,y)=traceX a (fun v => Q (v,y)) x := by
  induction a generalizing x with
  | nil => rfl
  | cons u p ih =>
    rw [List.map_cons,traceX,diff,show (u,(0:H))+(x,y)=(u+x,y) from Prod.ext rfl (zero_add _),
       ih,ih];rfl

theorem traceRight (a : List H) (Q : G×H → Bool) (x : G) (y : H) :
    traceX (a.map (fun g => ((0:G),g))) Q (x,y)=traceX a (fun v => Q (x,v)) y := by
  induction a generalizing y with
  | nil => rfl
  | cons u p ih =>
    rw [List.map_cons,traceX,diff,show ((0:G),u)+(x,y)=(x,u+y) from Prod.ext (zero_add _) rfl,
        ih,ih];rfl

theorem ParityCap.prod (l : ParityCap G k) (r : ParityCap H m) : ParityCap (G×H) (k+m) := by
  intro p f x t
  obtain ⟨w,⟨y,z⟩,len,all,e⟩ := traceReduce axisPair axisSees t
  obtain ⟨a,b,h,d⟩ := separateAxes all e
  rw [traceLeft] at d
  have := l _ _ _ d
  by_cases j : b.length≤m
  · omega
  have zero (v : G) : traceX (b.map (fun u => ((0:G),u))) f (v,z)=false := by
    rw [traceRight]
    exact Bool.eq_false_iff.mpr (fun h => j (r _ _ _ h))
  have g := traceMiss (F:=fun v => traceX (b.map (fun u => ((0:G),u))) f (v,z))
    (p:=a) (x:=y) (fun _ _ => zero _)
  exact (Bool.false_ne_true (g.symm.trans d)).elim
#print axioms ParityCap.prod

end RegisterLimit

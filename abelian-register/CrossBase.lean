import TopExact
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


/-- Six disjoint jumps leave no room for a positive base. -/
theorem noPositive (h : Bounded d a) (inj : Long d) (rad : a.r≤37)
    (wide : width d a≤10) (m : 1≤i) (le : i≤10) (e : a.base=mul d i) : False := by
  have jump (x y : Nat) (hx : x≤255) (p : y+38≤x) :
      ∃ k, i+1≤k ∧ k≤i+10 ∧ a.f x=mul d k+a.f y := by
    have u : B a (delta (a.f x) (a.base+a.f y)) :=
      .inr ⟨x,y,⟨hx,by omega,(delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨v,hv,t⟩ := h.2 _ u
    rw [delta_eq] at t
    have nz : v≠0 := by
      intro z
      rw [z,mul,zero_add] at t
      exact a.peak x y hx (by omega) t
    exact ⟨v+i,by omega,by omega,by rw [t,e,←add_assoc,←mul_add]⟩
  have iter (n : Nat) (bound : n≤6) :
      ∃ k, n*i+n≤k ∧ k≤n*i+n*10 ∧ a.f (38*n)=mul d k+a.f 0 := by
    induction n with
    | zero => exact ⟨0,by simp,by simp,by simp [mul,zero_add]⟩
    | succ n ih =>
      obtain ⟨k,u,v,r⟩ := ih (by omega)
      obtain ⟨j,p,q,s⟩ := jump (38*(n+1)) (38*n) (by omega) (by omega)
      rw [Nat.succ_mul]
      exact ⟨j+k,by omega,by omega,by rw [s,r,←add_assoc,←mul_add]⟩
  obtain ⟨k,u,v,r⟩ := iter 6 (by decide)
  obtain ⟨j,p,q,s⟩ := jump (38*6) 0 (by decide) (by decide)
  exact inj j k (by omega) (by omega) (cancelR _ _ _ (s.symm.trans r))

theorem baseIndex (h : Bounded d a) (inj : Long d) (rad : a.r≤37)
    (wide : width d a≤10) : ∃ i, i≤width d a ∧ a.base=mul (-d) i := by
  have point (x y) (hx : x≤255) (g : y+a.r<x) :
      ∃ i, i≤width d a ∧ a.f x=mul d i+(a.base+a.f y) := by
    have u : B a (delta (a.f x) (a.base+a.f y)) :=
      .inr ⟨x,y,⟨hx,by omega,(delta_spec _ _).symm⟩,g⟩
    obtain ⟨i,k,t⟩ := h.2 _ u
    exact ⟨_,k,(delta_eq _ _ _).mp t⟩
  have len := a.len
  have top := a.fit
  obtain ⟨i,j,z,hi,hj,eq⟩ : ∃ i j z, i≤width d a ∧ j≤width d a ∧
      mul d i+(z+a.f a.lo)=mul d j+(z+a.f a.hi) := by
    by_cases small : a.hi≤217
    · obtain ⟨i,u,p⟩ := point 255 a.lo (by decide) (by omega)
      obtain ⟨j,v,q⟩ := point 255 a.hi (by decide) (by omega)
      exact ⟨_,_,_,u,v,p.symm.trans q⟩
    obtain ⟨i,u,p⟩ := point a.lo 0 (by omega) (by omega)
    obtain ⟨j,v,q⟩ := point a.hi 0 top (by omega)
    exact ⟨j,i,0,v,u,by rw [zero_add,zero_add,p,q,←add_assoc,add_comm (mul d j),add_assoc]⟩
  by_cases le : i≤j
  · exact ⟨j-i,by omega,cancelR _ _ _ (a.eq.symm.trans (flip le eq))⟩
  have r : a.base=mul d (i-j) := by
    apply cancelR _ _ (a.f a.lo)
    rw [←a.eq]
    apply cancel z
    apply cancel (mul d j)
    rw [←eq,add_comm z (mul d (i-j)+a.f a.lo),add_assoc (mul d (i-j)),add_comm (a.f a.lo) z,
      ←add_assoc (mul d j),←mul_add,Nat.add_sub_of_le (by omega)]
  exact (noPositive h inj rad wide (by omega) (by omega) r).elim

theorem vanish (step : ∀ a∈l, ∃ i, i≤width d a ∧ a.base=mul (-d) i)
    (gen : Generates d) (root : bases l=0)
    (cap : total (width d) l<(elems (G:=G)).length) : ∀ a∈l, a.base=0 := by
  have sum : ∃ k, k≤total (width d) l ∧ bases l=mul (-d) k ∧ (k=0 → ∀ a∈l, a.base=0) := by
    clear cap root
    induction l with
    | nil => exact ⟨0,Nat.le_refl _,rfl,by simp⟩
    | cons a t ih =>
      obtain ⟨j,u,v⟩ := step a (by simp)
      obtain ⟨i,m,p,q⟩ := ih (fun b h => step b (by simp [h]))
      refine ⟨j+i,Nat.add_le_add u m,by rw [bases,v,p,mul_add],?_⟩
      intro eq b mb
      rcases List.mem_cons.mp mb with rfl|mb
      · rw [v,show j=0 by omega,mul]
      exact q (by omega) _ mb
  obtain ⟨k,u,v,w⟩ := sum
  rw [root] at v
  apply w
  apply Nat.eq_zero_of_not_pos
  intro pos
  have eq := opposite d k
  rw [←v,rightZero] at eq
  exact generatesDistinct gen 0 k pos (by omega) eq.symm

#print axioms baseIndex

end Slope.Grid

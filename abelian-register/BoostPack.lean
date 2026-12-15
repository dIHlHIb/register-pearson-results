import BoostAnchor
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}

theorem manyCopies {s A M B C n : Nat} (pos : 0<C) (bp : 0<B) (br : B≤n)
    (size : n*n≤1600*s) (gap : 1600*(M*C)<B*X) (eq : A=X/(C*n)+1) :
    M<s*A := by
  have h : X≤A*(C*n) := by
    have e := Nat.div_add_mod X (C*n)
    have f := Nat.mod_lt X (Nat.mul_pos pos (by omega : 0<n))
    rw [eq,Nat.succ_mul,Nat.mul_comm (X/(C*n))]
    omega
  have v : 1600*(M*(C*n))<1600*((s*A)*(C*n)) := calc
    _ = 1600*(M*C)*n := by ac_rfl
    _ < B*X*n := Nat.mul_lt_mul_of_pos_right gap (by omega)
    _ ≤ n*X*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ br)
    _ = n*n*X := by ac_rfl
    _ ≤ (1600*s)*(A*(C*n)) := Nat.mul_le_mul size h
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left v)

theorem packShift {I : Nat} (ip : 0<I)
    (many : sizeOfGroup G<card (bank N r)*(X/I+1)) (g : G) :
    ∃ d, I≤d ∧ d≤X ∧ Cash N r (mul g d) := by
  classical
  let v := Group.elems.filter (fun x => @decide (bank N r x) (Classical.propDecidable _))
  have mem (x) (h : x∈v) : bank N r x :=
    @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h).2
  apply Classical.byContradiction
  intro bad
  have ne (x y : G) (hx : x∈v) (hy : y∈v) (i j : Nat) (ij : i<j) (jle : j<X/I+1)
      (eq : x+mul g (i*I)=y+mul g (j*I)) : False := by
    have u : I≤j*I-i*I := by
      have := Nat.mul_le_mul_right I (show i+1≤j by omega)
      rw [Nat.succ_mul] at this;omega
    have h := (Nat.le_div_iff_mul_le ip).mp (show j≤X/I by omega)
    obtain ⟨m,p⟩ := mem _ hx
    obtain ⟨n,q⟩ := mem _ hy
    apply bad
    refine ⟨_,u,by omega,_,_,_,_,p,q,?_⟩
    apply cancelR _ _ (mul g (i*I))
    rw [eq,add_comm (mul g (j*I-i*I)),add_assoc,←mul_add,
        Nat.sub_add_cancel (by omega : i*I≤j*I)]
  have a := packCount (fun _ : G => True) (fun x i => x+mul g (i*I)) (n:=X/I+1)
    v (List.filter_sublist.nodup Group.nodup) (fun _ _ _ _ => trivial) (by
      intro x hx y hy i j hi hj eq
      rcases Nat.lt_trichotomy i j with t|t|t
      · exact (ne _ _ hx hy i j t hj eq).elim
      · subst j;exact ⟨cancelR _ _ _ eq,rfl⟩
      exact (ne _ _ hy hx j i t hi eq.symm).elim)
  exact Nat.not_lt_of_ge (Nat.le_trans a (bound _)) many

#print axioms packShift
structure Room (M K B X : Nat) : Prop where
  kp : 0<K
  bp : 0<B
  gap : 1600*(M*(100*K))<B*X
  thin : ∀ r : Nat, r*r≤1600*M → 100*K*r≤X

theorem assemble {B : Nat} (h : Room (sizeOfGroup G) K B X)
    (kill : Kills G E) (N : Nat) (v : List (Nat → G)) (g : G) :
    ∃ l w r d, v.Perm (l++w++r) ∧ Ready N E l r ∧ Cash N w (mul g d) ∧
      d≤2*X ∧ 100*K*w.length≤d ∧ (X≤d ∨ r.length<B) := by
  let P (d : Nat) :=  d≤2*X ∧ ∃ a w, v.Perm (a++w) ∧ Cash N w (mul g d) ∧ 100*K*w.length≤d
  have start : P 0 := ⟨by omega,v,[],by simp,Cash.zero _ _,by simp⟩
  obtain ⟨d,⟨du,a,w,perm,gain,cost⟩,best⟩ :=
    natMaximum P (2*X) (fun _ h => h.1) ⟨_,start⟩
  obtain ⟨l,r,t,e,u⟩ := reserveStrong N a kill
  have s := perm.trans (t.append_right w)
  rw [List.append_assoc] at s
  have j := s.trans ((List.perm_append_comm (l₁:=r) (l₂:=w)).append_left l)
  rw [←List.append_assoc] at j
  refine ⟨_,_,_,d,j,e,gain,du,cost,?_⟩
  by_cases f : X≤d
  · exact .inl f
  right
  by_cases small : r.length<B
  · exact small
  have b := h.bp
  have k := h.kp
  have ip : 0<100*K*r.length := Nat.mul_pos (by omega) (by omega)
  have n := manyCopies (by omega : 0<100*K) b (by omega : B≤r.length) u h.gap rfl
  obtain ⟨i,hi,top,c⟩ := packShift ip n g
  rw [List.append_assoc] at j
  have v' := best (d+i) ⟨by omega,l,w++r,j,by rw [mul_add];exact gain.join c,
    by rw [List.length_append,Nat.mul_add];omega⟩
  omega
#print axioms assemble
end RegisterLimit

import BoostLoops
namespace RegisterLimit
noncomputable def tally {α : Type} (P : α → Prop) (l : List α) :=
  (l.filter (fun x => @decide (P x) (Classical.propDecidable _))).length

section
variable {α β : Type} {A B C : α → Prop}
open Classical in
theorem tallyCons (P : α → Prop) (l : List α) (x : α) :
    tally P (x::l)=tally P l + (if P x then 1 else 0) := by
  classical
  by_cases e : P x <;> simp [tally,List.filter_cons,e]

theorem tallyCover (l : List α) (p : ∀ x, A x → B x ∨ C x) :
    tally A l ≤ tally B l+tally C l := by
  classical
  induction l with
  | nil => simp [tally]
  | cons x l ih =>
    rw [tallyCons,tallyCons,tallyCons]
    by_cases a : A x
    · rcases p x a with h|h
      · rw [if_pos h];split <;> split <;> omega
      rw [if_pos h];split <;> split <;> omega
    rw [if_neg a];omega

theorem tallyBy (l : List α) (v : List β) (f : α → β) (b : Nat)
    (cover : ∀ x, A x → f x∈v) (each : ∀ y∈v, tally (fun x => A x ∧ f x=y) l≤b) :
    tally A l ≤ v.length*b := by
  induction v generalizing A with
  | nil =>
    have h (x : α) : ¬A x := fun a => List.not_mem_nil (cover x a)
    simp [tally,h]
  | cons y v ih =>
    have u := each y (by simp)
    let T := fun x => A x ∧ f x∈v
    have t := ih (A:=T) (fun _ h => h.2) (by
      intro z hz
      have e : (fun x => T x ∧ f x=z)=(fun x => A x ∧ f x=z) := by
        funext x;apply propext
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rw [a.2];exact hz⟩,a.2⟩⟩
      rw [e];exact each z (List.mem_cons_of_mem _ hz))
    have s := tallyCover (A:=A) (B:=fun x => A x ∧ f x=y) (C:=T) l (fun x h => by
      rcases List.mem_cons.mp (cover x h) with a|a
      · exact .inl ⟨h,a⟩
      exact .inr ⟨h,a⟩)
    rw [List.length_cons,Nat.succ_mul];omega

theorem tallyAppend (l w : List α) (P : α → Prop) : tally P (l++w)=tally P l+tally P w :=
  by simp [tally,List.filter_append]

theorem tallyPerm {l w : List α} (h : l.Perm w) (P : α → Prop) : tally P l=tally P w :=
  (h.filter _).length_eq
theorem tallyBound (l : List α) (P : α → Prop) : tally P l≤l.length :=
  List.length_filter_le _ _
end
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}

def Active (S : G → Prop) (q : G → Int) (K : Nat) (x : G) :=
  S x ∧ 0<q x ∧ q x<K

theorem Strict.activeSize (p : Strict S q L) (u : m*K≤L) (hp : 0<m)
    (bound : (Group.elems (G:=G)).length≤m*t) :
    card (Active S q K) ≤ K*t := by
  classical
  have key (j : Nat) :
      tally (fun x => Active S q K x ∧ (q x).toNat=j) Group.elems ≤ t := by
    let v := Group.elems.filter (fun x => @decide (Active S q K x ∧ (q x).toNat=j) (Classical.propDecidable _))
    have ok (x : G) (e : x∈v) : Active S q K x ∧ (q x).toNat=j :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp e).2
    change v.length≤t
    cases hv : v with
    | nil => simp
    | cons h l =>
      rw [←hv]
      obtain ⟨⟨hg,pos,top⟩,_⟩ := ok h (by rw [hv];simp)
      have d := packCount (fun _ : G => True) (fun x i => x+mul h i) (n:=m)
        v (List.filter_sublist.nodup Group.nodup) (fun _ _ _ _ => trivial) (by
          intro x hx y hy a b ha hb eq
          obtain ⟨⟨i,r,_⟩,a'⟩ := ok x hx
          obtain ⟨⟨j,s,_⟩,b'⟩ := ok y hy
          exact p.lane hg pos (by omega : q h≤K) u (by omega) (by omega) i j (by omega) eq)
      have f := Nat.le_trans d (Nat.le_trans (UniqueSum.bound _) bound)
      rw [Nat.mul_comm m t] at f
      exact Nat.le_of_mul_le_mul_right f hp
  have z := tallyBy (A:=Active S q K) Group.elems (List.range K)
    (fun x => (q x).toNat) t (by
      intro x h;obtain ⟨_,a,b⟩ := h;exact List.mem_range.mpr (by dsimp;omega)) (fun x _ => key x)
  rw [List.length_range] at z
  exact z

noncomputable def freq (N : Nat) (l : List (Nat → G)) (x : G) := tally (fun f => value f N=x) l

theorem heavyCount (q : G → Int) (N K : Nat) (l : List (Nat → G)) :
    heavy N K (labels q l)=tally (fun f => (K:Int)≤q (value f N)) l := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    classical
    rw [tallyCons,←ih]
    by_cases k : (K:Int)≤q (value f N) <;>
      simp [heavy,labels,List.filter_cons,k]

theorem findActive (S : G → Prop) (q : G → Int) (N K J : Nat) (l : List (Nat → G))
    (inside : ∀ f∈l, S (value f N))
    (rise : heavy N K (labels q l)+card (Active S q K)*J < heavy N 1 (labels q l)) :
    ∃ x, Active S q K x ∧ J<freq N l x := by
  classical
  let A := Active S q K
  let v := Group.elems.filter (fun x => decide (A x))
  apply Classical.byContradiction
  intro bad
  have upper := tallyBy (A:=fun f => A (value f N)) l v (fun f => value f N) J
    (fun f h => List.mem_filter.mpr ⟨complete _,decide_eq_true h⟩) (by
      intro y hy
      have a : A y := of_decide_eq_true (List.mem_filter.mp hy).2
      have e : (fun f : Nat → G => A (value f N) ∧ value f N=y)=(fun f => value f N=y) := by
        funext f;apply propext;exact ⟨And.right,fun t => ⟨by rw [t];exact a,t⟩⟩
      rw [e];exact Nat.le_of_not_lt (fun t => bad ⟨y,a,t⟩))
  have lower : heavy N 1 (labels q l) ≤ heavy N K (labels q l)+tally (fun f => A (value f N)) l := by
    rw [heavyCount,heavyCount]
    clear rise upper bad
    induction l with
    | nil => simp [tally]
    | cons f l ih =>
      have s := inside f (by simp)
      have j := ih (fun u a => inside u (List.mem_cons_of_mem f a))
      rw [tallyCons,tallyCons,tallyCons]
      by_cases h : (K:Int)≤q (value f N)
      · rw [if_pos h];split <;> split <;> omega
      by_cases d : (1:Nat)≤q (value f N)
      · have e : A (value f N) := ⟨s,by omega,by omega⟩
        rw [if_pos e];split <;> omega
      rw [if_neg d];omega
  change _≤card (Active S q K)*J at upper
  omega
#print axioms Strict.activeSize
#print axioms findActive
end RegisterLimit

import WeightRank
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {W U : V G → Prop}

omit [Group G] in
theorem extendSpace (z : W nilV) (add : Closed W) (out : ¬W F) (l : List (V G)) :
    ∃ U : V G → Prop, (∀ A, W A → U A) ∧ Closed U ∧ ¬U F ∧
      ∀ A∈l, U A ∨ U (plusV A F) := by
  induction l generalizing W with
  | nil => exact ⟨W,fun _ a => a,add,out,by simp⟩
  | cons A l ih =>
    by_cases e : W (plusV A F)
    · obtain ⟨U,u,c,o,t⟩ := ih z add out
      refine ⟨U,u,c,o,?_⟩
      intro B m
      rcases List.mem_cons.mp m with rfl|m
      · exact .inr (u _ e)
      exact t _ m
    let V' (B : V G) := W B ∨ W (plusV B A)
    have v : Closed V' := by
      rintro B C (p|p) (q|q)
      · exact .inl (add _ _ p q)
      · exact .inr (by rw [vassoc];exact add _ _ p q)
      · exact .inr (by rw [vcomm B C,vassoc]; exact add _ _ q p)
      · have t := add _ _ p q
        rw [vshuffle,cancelV,vn] at t
        exact .inl t
    have o : ¬V' F := by unfold V';rw [vcomm F A];exact fun h => e (h.resolve_left out)
    obtain ⟨U,u,c,f,t⟩ := ih (show V' nilV from .inl z) v o
    refine ⟨U,fun _ h => u _ (.inl h),c,f,?_⟩
    intro B m
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl (u _ (.inr (by rwa [cancelV])))
    exact t _ m

def Tag (W : V G → Prop) (F A : V G) (c : Bool) :=
  if c then W (plusV A F) else W A

omit [Group G] in
theorem Tag.add (p : Closed W) {A B : V G} {u v : Bool}
    (a : Tag W F A u) (c : Tag W F B v) :
    Tag W F (plusV A B) (xor u v) := by
  cases u <;> cases v <;> simp only [Tag, Bool.false_eq_true,if_false,if_true,
    Bool.false_xor,Bool.xor_false,Bool.xor_self] at *
  · exact p _ _ a c
  · rw [vassoc];exact p _ _ a c
  · rw [vcomm A B,vassoc];exact p _ _ c a
  have t := p _ _ a c
  rwa [vshuffle,cancelV,vn] at t

omit [Group G] in
theorem Tag.off {A : V G} {u : Bool} (s : Closed W) (avoid : ¬W F) (a : W A)
    (tag : Tag W F A u) : u=false := by
  cases u with
  | false => rfl
  | true =>
    have m := s A (plusV A F) a tag
    rw [←vassoc,cancelV,nv] at m;contradiction

theorem mark (z : W nilV) (add : Closed W) (out : ¬W F) :
    ∃ (U : V G → Prop) (c : V G), (∀ A, W A → U A) ∧ Closed U ∧ ¬U F ∧ c 0=true ∧
      ∀ x, Tag U F (tr x F) (c x) := by
  classical
  obtain ⟨U,s,a,o,t⟩ := extendSpace z add out ((elems (G:=G)).map (fun x => tr x F))
  refine ⟨U,fun x => decide (¬U (tr x F)),s,a,o,?_,?_⟩
  · have e : tr 0 F=F := by funext x;rw [tr,rightZero]
    simp [e,o]
  intro x
  have p := t (tr x F) (List.mem_map.mpr ⟨x,complete _,rfl⟩)
  unfold Tag
  simp only [decide_eq_true_eq]
  split
  · exact p.resolve_left (by assumption)
  exact Classical.byContradiction (by assumption)

theorem markStep {c : V G} (s : Closed W) (t : ∀ x, Tag W F (tr x Q) (c x)) (g : G) :
    ∀ x, Tag W F (tr x (dr g Q)) (dr g c x) := by
  intro x
  have z : tr x (tr g Q)=tr (x+g) Q := by funext y;unfold tr;rw [add_assoc]
  unfold dr
  rw [(trLin _).add,z]
  exact Tag.add s (t x) (t (x+g))

theorem markPow {c : V G} (s : Closed W) (t : ∀ x, Tag W F (tr x Q) (c x)) (g : G) (k : Nat) :
    ∀ x, Tag W F (tr x (powD g k Q)) (powD g k c x) := by
  induction k with
  | zero => exact t
  | succ k ih => exact markStep s ih g

theorem force (ax : Axes g h) (hh : h+h=0)
    (z : W nilV) (add : Closed W) (e : Nat → G) (fit : max j (2*k)*r≤n)
    (a : ∀ x, W (tr x (powD g j F))) (b : ∀ x, W (tr x (powD g k (dr h F))))
    (big : ∀ x y, x≤n → y+r≤x → W (tr (delta (e x) (e y)) F)) : W F := by
  apply Classical.byContradiction
  intro no
  obtain ⟨U,c,s,l,o,f,p⟩ := mark z add no
  have lo : powD g j c=nilV := by
    funext x
    exact Tag.off l o (s _ (a x)) (markPow l p g j x)
  have hi : powD g k (dr h c)=nilV := by
    funext x
    exact Tag.off l o (s _ (b x)) (markPow l (markStep l p h) g k x)
  obtain ⟨x,y,u,v,d⟩ := flagSpacing ax hh lo hi f e fit
  have := Tag.off l o (s _ (big _ _ u v)) (p _)
  rw [d] at this;contradiction
#print axioms force

end RegisterLimit.Weighted

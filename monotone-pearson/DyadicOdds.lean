import DyadicHash

/-! Exact finite counting over all odd multipliers. We factor the
    separation as an odd part times a power of two. On each of the two
    short arcs next to zero, a collision is encoded by the low odd
    residue and the quotient of the multiplier by its reduced period. -/
namespace DyadicOdds
open DyadicHash

def odds (P : Nat) := (List.range P).filter (fun a => a%2==1)

instance (a D M i j t : Nat) : Decidable (Hit a D M i j t) := by
  unfold Hit
  infer_instance

theorem oddsEven (w : Nat) : (odds (2*w)).length=w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.mul_succ,show 2*w+2=2*w+1+1 by omega]
    have z : (2*w)%2=0 := by omega
    have o : (2*w+1)%2=1 := by omega
    unfold odds at *
    rw [List.range_succ,List.range_succ,List.filter_append,List.filter_append,
      List.length_append,List.length_append,ih]
    simp [z,o]

private theorem distinct (l : List Nat) (p : Nat → Bool) (nd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => off (List.mem_filter.mp h).1,ih tail⟩
    · exact ih tail

private theorem injectCount (l t : List Nat) (f : Nat → Nat) (nd : l.Nodup)
    (mem : ∀ a∈l, f a∈t)
    (inj : ∀ a∈l, ∀ b∈l, f a=f b → a=b) : l.length≤t.length := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (mem a (by simp))
    have b := ih (p++q) tail (by
      intro x hx
      have eq := mem x (by simp [hx])
      have ne : f x ≠ f a := by
        intro h
        have := inj x (by simp [hx]) a (by simp) h
        exact off (this ▸ hx)
      simpa [ne] using eq) (by
        intro x hx y hy
        exact inj x (by simp [hx]) y (by simp [hy]))
    simp only [List.length_cons,List.length_append] at *
    omega

private theorem factor (u : Nat) (up : 0<u) :
    ∃ l v : Nat, v%2=1 ∧ u=v*2^l := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases odd : u%2=1
    · exact ⟨0,u,odd,by simp⟩
    obtain ⟨l,v,o,eq⟩ := ih (u/2) (by omega) (by omega)
    refine ⟨l+1,v,o,?_⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,←eq]
    omega

private theorem quotientCancel {a b L v : Nat} (lp : 0<L) (co : Nat.gcd L v=1)
    (div : a/L=b/L) (rem : a*v%L=b*v%L) : a≤b := by
  have x := Nat.div_add_mod (a*v) L
  have y := Nat.div_add_mod (b*v) L
  have dv : L∣(a-b)*v := by
    refine ⟨a*v/L-b*v/L,?_⟩
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  have g := Nat.dvd_mul_gcd_iff_dvd_mul.mpr dv
  rw [co,Nat.mul_one] at g
  have ax := Nat.div_add_mod a L
  rw [div] at ax
  have bx := Nat.div_add_mod b L
  have small : a-b<L := by
    have := Nat.mod_lt a lp
    omega
  have := Nat.mod_eq_zero_of_dvd g
  rw [Nat.mod_eq_of_lt small] at this
  omega

def rank (L g c a : Nat) := c/2*g+a/L

private theorem shortRank {L g c a D : Nat} (lp : 0<L) (size : a<L*g)
    (odd : c%2=1) (arc : c*g<2*D) (divide : g∣D) : rank L g c a<D := by
  obtain ⟨z,rfl⟩ := divide
  rw [show 2*(g*z)=(2*z)*g by ac_rfl] at arc
  have small := Nat.lt_of_mul_lt_mul_right arc
  have q : a/L<g := (Nat.div_lt_iff_lt_mul lp).mpr (by rwa [Nat.mul_comm])
  have bill := Nat.mul_le_mul_right g (show c/2+1≤z by omega)
  rw [Nat.succ_mul,Nat.mul_comm z] at bill
  unfold rank
  omega

private theorem sameRank {L g a b c d : Nat} (lp : 0<L) (sa : a<L*g)
    (sb : b<L*g) (ca : c%2=1) (cb : d%2=1) (eq : rank L g c a=rank L g d b) :
    c=d ∧ a/L=b/L := by
  have qa : a/L<g := (Nat.div_lt_iff_lt_mul lp).mpr (by rwa [Nat.mul_comm])
  have qb : b/L<g := (Nat.div_lt_iff_lt_mul lp).mpr (by rwa [Nat.mul_comm])
  unfold rank at eq
  have same : c/2=d/2 := by
    rcases Nat.lt_trichotomy (c/2) (d/2) with lt|same|gt
    · have := Nat.mul_le_mul_right g lt
      rw [Nat.succ_mul] at this
      have impossible : c/2*g+a/L<d/2*g+b/L :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left qa _) (Nat.le_trans this (Nat.le_add_right _ _))
      exact False.elim ((Nat.ne_of_lt impossible) eq)
    · exact same
    · have := Nat.mul_le_mul_right g gt
      rw [Nat.succ_mul] at this
      have impossible : d/2*g+b/L<c/2*g+a/L :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left qb _) (Nat.le_trans this (Nat.le_add_right _ _))
      exact False.elim ((Nat.ne_of_lt impossible) eq.symm)
  rw [same] at eq
  omega

def bin (v L g D a : Nat) :=
  let r := a*v%L
  if r*g<2*D then rank L g r a else D+rank L g (L-r) a

private theorem divisor {l d c : Nat} (cp : 0<c) (lt : c*2^l<2*2^d) : 2^l∣2^d := by
  have h := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ cp) lt
  rw [Nat.mul_comm (2:Nat) (2^d),←Nat.pow_succ] at h
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
  exact Nat.pow_dvd_pow 2 (by omega)

private theorem slot {l d L r a : Nat} (lp : 0<L) (even : L%2=0)
    (sa : a<L*2^l) (small : r<L) (odd : r%2=1)
    (near : r*2^l<2*2^d ∨ L*2^l<r*2^l+2*2^d) :
    (r*2^l<2*2^d ∧ rank L (2^l) r a<2^d) ∨
      (¬r*2^l<2*2^d ∧ rank L (2^l) (L-r) a<2^d) := by
  by_cases lt : r*2^l<2*2^d
  · exact Or.inl ⟨lt,shortRank lp sa odd lt (divisor (by omega) lt)⟩
  · have arc : (L-r)*2^l<2*2^d := by
      have := Nat.pow_pos (n:=d) (by decide : 0<2)
      rw [Nat.sub_mul]; omega
    exact Or.inr ⟨lt,shortRank lp sa (by omega) arc (divisor (by omega) arc)⟩

private theorem count {l d L v : Nat} {xs : List Nat} (lp : 0<L) (even : L%2=0)
    (co : Nat.gcd L v=1) (vo : v%2=1) (nd : xs.Nodup)
    (law : ∀ a∈xs, a<L*2^l ∧ a%2=1 ∧
      (a*v%L*2^l<2*2^d ∨ L*2^l<a*v%L*2^l+2*2^d)) :
    xs.length≤2*2^d := by
  have odd (a : Nat) (ha : a∈xs) : a*v%L%2=1 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even),Nat.mul_mod,
      (law a ha).2.1,vo]
  have info (a : Nat) (ha : a∈xs) :=
    slot lp even (law a ha).1 (Nat.mod_lt (a*v) lp) (odd a ha) (law a ha).2.2
  rw [←List.length_range (n:=2*2^d)]
  apply injectCount _ _ (bin v L (2^l) (2^d)) nd
  · intro a ha
    apply List.mem_range.mpr
    unfold bin
    dsimp only
    rcases info a ha with ⟨cond,h⟩|⟨cond,h⟩
    · rw [if_pos cond]; omega
    · rw [if_neg cond]; omega
  · intro a ha b hb eq
    have ax := (law a ha).1
    have bx := (law b hb).1
    have equal : a*v%L=b*v%L ∧ a/L=b/L := by
      unfold bin at eq
      dsimp only at eq
      rcases info a ha with ⟨c,h⟩|⟨c,h⟩ <;> rcases info b hb with ⟨e,z⟩|⟨e,z⟩
      · rw [if_pos c,if_pos e] at eq
        exact sameRank lp ax bx (odd a ha) (odd b hb) eq
      · rw [if_pos c,if_neg e] at eq
        omega
      · rw [if_neg c,if_pos e] at eq
        omega
      · rw [if_neg c,if_neg e] at eq
        have sa := Nat.mod_lt (a*v) lp
        have sb := Nat.mod_lt (b*v) lp
        have oa := odd a ha
        have ob := odd b hb
        obtain ⟨x,y⟩ := sameRank lp ax bx (c:=L-a*v%L) (d:=L-b*v%L)
          (by omega) (by omega) (Nat.add_left_cancel eq)
        exact ⟨by omega,y⟩
    exact Nat.le_antisymm (quotientCancel lp co equal.2 equal.1)
      (quotientCancel lp co equal.2.symm equal.1.symm)

/-- More generally any duplicate-free list of offending odd multipliers
    in the complete range has at most 2D elements. -/
theorem badCount {M D u : Nat} {xs : List Nat}
    (dp : ∃ d : Nat, D=2^d) (mp : ∃ m : Nat, M=2^m)
    (up : 0<u) (small : u<M*D) (nd : xs.Nodup)
    (bad : ∀ a∈xs, a<M*D ∧ a%2=1 ∧
      (a*u%(M*D)<2*D ∨ M*D<a*u%(M*D)+2*D)) :
    xs.length≤2*D := by
  obtain ⟨d,rfl⟩ := dp
  obtain ⟨m,rfl⟩ := mp
  obtain ⟨l,v,odd,rfl⟩ := factor u up
  have lt := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left (2^l) (show 0<v by omega)) small
  rw [←Nat.pow_add] at lt
  have range := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  let L := 2^(m+d-l)
  have decomp : 2^m*2^d=L*2^l := by
    unfold L
    rw [←Nat.pow_add,←Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have lp : 0<L := Nat.pow_pos (by decide)
  have even : L%2=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_of_pow_dvd (p:=2) (k:=m+d-l) (by omega) (Nat.dvd_refl _)
  have co : Nat.gcd L v=1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_rec,odd,Nat.gcd_one_left]
  apply count (l:=l) lp even co odd nd
  intro a ha
  have b := bad a ha
  rw [decomp,←Nat.mul_assoc a v,Nat.mul_mod_mul_right] at b
  exact b

/-- Counting formulation of the per-pair collision probability 4/M
    under a uniform draw from the odd residues modulo M*D. -/
theorem probability {D M i j t : Nat} (dp : ∃ d : Nat, D=2^d)
    (mp : ∃ m : Nat, M=2^m) (big : 2≤M) (diff : i+j≠t)
    (small : i+j-t+(t-(i+j))<M*D) :
    M*((odds (M*D)).filter (fun a => decide (Hit a D M i j t))).length ≤
      4*(odds (M*D)).length := by
  have pos : 0<D := by obtain ⟨d,rfl⟩ := dp; exact Nat.pow_pos (by decide)
  have even : 2∣M := by
    obtain ⟨m,rfl⟩ := mp
    cases m with
    | zero => contradiction
    | succ m => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  let xs := (odds (M*D)).filter (fun a => decide (Hit a D M i j t))
  have nd : xs.Nodup := distinct _ _ (distinct _ _ List.nodup_range)
  have cap : xs.length≤2*D := by
    apply badCount dp mp (by omega) small nd
    intro a ha
    obtain ⟨member,hit⟩ := List.mem_filter.mp ha
    obtain ⟨ra,oa⟩ := List.mem_filter.mp member
    have yes : Hit a D M i j t := of_decide_eq_true hit
    exact ⟨List.mem_range.mp ra,by simpa using oa,(falseHit pos big diff yes).2⟩
  apply Nat.le_trans (Nat.mul_le_mul_left M cap)
  obtain ⟨z,rfl⟩ := even
  rw [Nat.mul_assoc 2 z D,oddsEven]
  change 2*z*(2*D)≤(2*2)*(z*D)
  exact Nat.le_of_eq (by ac_rfl)

#print axioms oddsEven
#print axioms badCount
#print axioms probability
end DyadicOdds

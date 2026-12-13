import PlateauDecode
import PlateauExact

/-! In a common-step quantizer with individual threshold offsets, each
nonzero offset costs precisely one extra state at the tight radius. -/
namespace Slope
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G}
variable {t N c r D : Nat} {e : RegisterLower.Code G} {dec : G → Nat} {h : Nat → Nat}

theorem phaseSum (t : Nat) (e : RegisterLower.Code G) (d : G) (x z : Inputs)
    (row : ∀ i, i<t → e i (x i)=mul d (z i)+e i 0) :
    msg t e x=mul d (count t z)+msg t e (fun _ => 0) := by
  induction t with
  | zero => exact (zero_add _).symm
  | succ t ih =>
    change e t (x t)+msg t e x=mul d (count t z+z t)+(e t 0+msg t e (fun _ => 0))
    rw [row t (by omega),ih (fun i hi => row i (by omega)),mul_add]
    letI : Std.Associative (fun a b : G => a+b) := ⟨add_assoc⟩
    letI : Std.Commutative (fun a b : G => a+b) := ⟨add_comm⟩
    ac_rfl

private theorem lastLevel {v : Nat} (rect : (r+1)*(c+1)=N+1) (small : v≤r) :
    (N+v)/(r+1) = c + (if v=0 then 0 else 1) := by
  rw [Nat.mul_succ] at rect
  split
  · rw [show N+v=(r+1)*c+r by omega,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : r<r+1)]
  · rw [show N+v=(r+1)*(c+1)+(v-1) by rw [Nat.mul_succ]; omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : v-1<r+1),Nat.add_zero]

theorem phaseLowLevel (t c k : Nat) :
    count t (fun i => min c (k-i*c))=min k (t*c) := by
  induction t with
  | zero => simp [count]
  | succ t ih => rw [count,ih,Nat.succ_mul]; omega

/-- The least index representing the top code is less than half of it
if there is any repetition. This uses only group cancellation. -/
private theorem folded {K : Nat} (le : (Group.elems (G:=G)).length≤K) (d : G) :
    ∃ u, 2*u<K ∧ mul d K=mul d u := by
  obtain ⟨u,same,leastU⟩ := least (fun j => mul d K=mul d j) K rfl
  have lt : u<K := by
    apply Nat.lt_of_not_ge
    intro big
    have distinct (i j : Nat) (ij : i<j) (last : j<K+1) (eq : mul d i=mul d j) : False := by
      have alt : mul d K=mul d (i+(K-j)) := by
        rw [mul_add,eq,←mul_add,Nat.add_sub_of_le (by omega)]
      have := leastU _ alt
      omega
    have := Nat.le_trans (imageLower (mul d) (K+1) distinct) (bound _)
    omega
  refine ⟨u,?_,same⟩
  apply Nat.lt_of_not_ge
  intro twice
  have alt : mul d K=mul d (u-(K-u)) := by
    rw [same]
    apply RegisterLower.cancel (mul d (K-u))
    rw [←mul_add,←mul_add,Nat.sub_add_cancel (by omega),
      Nat.add_sub_of_le (by omega),same]
  have := leastU _ alt
  omega

/-- Necessity permits an arbitrary finite abelian group, even when
the shared increment does not generate the group. -/
theorem phaseCapacity (works : Register.Works t N D e dec) (hc : 2≤c)
    (rect : (r+1)*(c+1)=N+1) (cost : 2*D≤r*t)
    (small : ∀ i, i<t → h i≤r)
    (form : ∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0) :
    c*t+count t (fun i => if h i=0 then 0 else 1) < (Group.elems (G:=G)).length := by
  apply Nat.lt_of_not_ge
  intro le
  let z := fun i => if h i=0 then 0 else 1
  let K := c*t+count t z
  obtain ⟨u,half,same⟩ := folded le d
  change 2*u<K at half
  change mul d K=mul d u at same
  have boundZ := Counting.mono t z (fun _ => 1) (by intro i _; simp [z]; split <;> decide)
  rw [Counting.const,Nat.mul_one] at boundZ
  have ct := Nat.mul_le_mul_right t hc
  have low : u<c*t := by unfold K at half; omega
  let q := fun i => min c (u-i*c)
  let x := fun i => (r+1)*q i
  have sumQ : count t q=u := by
    unfold q
    rw [phaseLowLevel,Nat.mul_comm t c,Nat.min_eq_left (by omega)]
  have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
  have fits : Fits t N x := by
    intro i _
    have := Nat.mul_le_mul_left (r+1) (Nat.min_le_left c (u-i*c))
    unfold x q
    omega
  have bottom : msg t e x = mul d u + msg t e (fun _ => 0) := by
    rw [←sumQ]
    apply phaseSum
    intro i hi
    have eq := form i hi (x i) (fits i hi)
    have := small i hi
    unfold x at eq
    rwa [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : h i<r+1),Nat.add_zero] at eq
  have top : msg t e (fun _ => N) = mul d K + msg t e (fun _ => 0) := by
    have lev : K=count t (fun i => c+z i) := by
      rw [Counting.add,Counting.const,Nat.mul_comm]
    rw [lev]
    apply phaseSum
    intro i hi
    have eq := form i hi N (Nat.le_refl _)
    rwa [lastLevel rect (small i hi)] at eq
  have coll := Register.collision works (fun _ => N) x (fun _ _ => Nat.le_refl _) fits
    (by rw [top,bottom,same])
  unfold x at coll
  rw [Counting.const,Counting.scale,sumQ,Nat.mul_comm t N,←endp,Nat.add_mul,Nat.mul_assoc] at coll
  have := Nat.mul_lt_mul_of_pos_left low (by omega : 0<r+1)
  omega

#print axioms phaseCapacity

omit [Group G] in
private theorem sourceLength (s t : List G) (nd : s.Nodup)
    (sub : ∀ x ∈ s, x ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    obtain ⟨n,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨u,w,rfl⟩ := List.append_of_mem (sub x (by simp))
    have tail := ih (u++w) nd' (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      have a := sub y (by simp [hy])
      simpa [ne] using a)
    simp only [List.length_append,List.length_cons] at *
    omega

/-- A generating step has no repetitions below the group order. -/
theorem generatesDistinct (gen : Generates d) (i j : Nat) (lt : i<j)
    (low : j<(Group.elems (G:=G)).length) : mul d i ≠ mul d j := by
  intro eq
  have cover (x : G) (_ : x∈Group.elems) : x∈(List.range j).map (mul d) := by
    obtain ⟨v,_,same⟩ := gen x
    obtain ⟨u,rep,leastU⟩ := least (fun k => x=mul d k) v same
    refine List.mem_map.mpr ⟨u,List.mem_range.mpr ?_,rep.symm⟩
    apply Nat.lt_of_not_ge
    intro big
    have := leastU (i+(u-j)) (by
      change x=mul d (i+(u-j))
      rw [rep,mul_add,eq,←mul_add,Nat.add_sub_of_le big])
    omega
  have len := sourceLength _ _ Group.nodup cover
  rw [List.length_map,List.length_range] at len
  omega

/-- The decoder subtracts the total phase after centering, clamping
at zero. Any unused states may be assigned arbitrary values. -/
theorem phaseSufficient (rect : (r+1)*(c+1)=N+1) (budget : r*t≤2*D)
    (small : ∀ i, i<t → h i≤r)
    (form : ∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0)
    (gen : Generates d)
    (cap : c*t+count t (fun i => if h i=0 then 0 else 1) < (Group.elems (G:=G)).length) :
    ∃ dec, Register.Works t N D e dec := by
  let o := msg t e (fun _ => 0)
  let inv := fun x => Classical.choose (gen x)
  have invert (k : Nat) (lt : k < (Group.elems (G:=G)).length) :
      inv (delta (mul d k+o) o)=k := by
    have sub : delta (mul d k+o) o=mul d k := (delta_eq _ _ _).mpr rfl
    rw [sub]
    have spec : inv (mul d k) < (Group.elems (G:=G)).length ∧ mul d k=mul d (inv (mul d k)) :=
      Classical.choose_spec (gen (mul d k))
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big spec.1 spec.2)
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big lt spec.2.symm)
  refine ⟨fun y => (r+1)*inv (delta y o)+D-count t h,?_⟩
  intro x fit
  let q := fun i => (x i+h i)/(r+1)
  have low : count t q < (Group.elems (G:=G)).length := by
    have boundQ := Counting.mono t q (fun i => c+(if h i=0 then 0 else 1)) (by
      intro i hi
      dsimp only [q]
      rw [←lastLevel rect (small i hi)]
      exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ r)).mpr
        (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_right (fit i hi) _)))
    rw [Counting.add,Counting.const,Nat.mul_comm t c] at boundQ
    exact Nat.lt_of_le_of_lt boundQ cap
  have code : msg t e x=mul d (count t q)+o :=
    phaseSum t e d x q (fun i hi => form i hi _ (fit i hi))
  have lower := Counting.mono t (fun i => (r+1)*q i) (fun i => x i+h i)
    (fun i _ => Nat.mul_div_le _ _)
  have upper := Counting.mono t (fun i => x i+h i) (fun i => (r+1)*q i+r) (by
    intro i _
    have remainder := Nat.mod_add_div (x i+h i) (r+1)
    have rem_lt := Nat.mod_lt (x i+h i) (by omega : 0<r+1)
    change x i+h i ≤ (r+1)*((x i+h i)/(r+1))+r
    omega)
  rw [Counting.scale,Counting.add] at lower
  rw [Counting.add,Counting.add,Counting.scale,Counting.const,Nat.mul_comm t r] at upper
  dsimp only
  rw [code,invert _ low]
  omega

#print axioms generatesDistinct
#print axioms phaseSufficient
end Slope

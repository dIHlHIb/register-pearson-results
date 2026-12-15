import Plateau

namespace Slope
open UniqueSum UniqueSum.Group
variable {N c r : Nat} {G : Type} [Group G] {d : G}

theorem coveredChain {a : RowN N G} (radius : a.r=r) (reg : a.base=0)
    (cap : ∀ x, B a x → ∃ i, i≤c ∧ x=mul d i)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (x : Nat → Nat) (fit : ∀ j, j≤c → x j≤N)
    (apart : ∀ i j, i<j → j≤c → x i+r<x j) :
    ∀ j, j≤c → a.f (x j)=mul d j+a.f (x 0) := by
  have difference (i j : Nat) (ij : i<j) (jc : j≤c) :
      ∃ k, 0<k ∧ k≤c ∧ a.f (x j)=mul d k+a.f (x i) := by
    have gap := apart i j ij jc
    rw [←radius] at gap
    let v := delta (a.f (x j)) (a.f (x i))
    have mem : B a v := Or.inr ⟨x j,x i,⟨fit j jc,fit i (by omega),by
      rw [reg,zero_add]; exact (delta_spec _ _).symm⟩,gap⟩
    obtain ⟨k,hk,eq⟩ := cap _ mem
    have val := (delta_eq _ _ _).mp eq
    refine ⟨k,?_,by omega,val⟩
    by_cases z : k=0
    · rw [z] at val
      exact False.elim (a.sep _ _ (fit j jc) gap (by simpa [mul,zero_add] using val))
    · omega
  have rep (j : Nat) : ∃ k, j≤c → k≤c ∧ a.f (x j)=mul d k+a.f (x 0) := by
    by_cases zero : j=0
    · subst j; exact ⟨0,fun _ => ⟨Nat.zero_le _,(zero_add _).symm⟩⟩
    · by_cases inside : j≤c
      · obtain ⟨k,_,hk,val⟩ := difference 0 j (by omega) inside
        exact ⟨k,fun _ => ⟨hk,val⟩⟩
      · exact ⟨0,fun h => False.elim (inside h)⟩
  let index := fun j => Classical.choose (rep j)
  have spec (j : Nat) (hj : j≤c) :
      index j≤c ∧ a.f (x j)=mul d (index j)+a.f (x 0) := Classical.choose_spec (rep j) hj
  have grow (j : Nat) (hj : j<c) : index j<index (j+1) := by
    obtain ⟨k,hk,kc,val⟩ := difference j (j+1) (by omega) (by omega)
    rw [(spec (j+1) (by omega)).2,(spec j (by omega)).2,←add_assoc,←mul_add] at val
    have same := cancelR _ _ _ val
    have bound1 := (spec (j+1) (by omega)).1
    have bound2 := (spec j (by omega)).1
    by_cases l : index (j+1)<k+index j
    · exact False.elim (inj _ _ l (by omega) same)
    · omega
  have spread (i n : Nat) (endp : i+n≤c) : index i+n≤index (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      have next := grow (i+n) (by omega)
      simpa only [Nat.add_succ] using (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt prev next))
  intro j hj
  obtain ⟨_,result⟩ := spec j hj
  have lower := spread 0 j (by omega)
  have upper := spread j (c-j) (by omega)
  have cap := (spec c (Nat.le_refl _)).1
  rw [Nat.zero_add] at lower
  rw [Nat.add_sub_of_le hj] at upper
  rwa [show index j=j by omega] at result

theorem regularChain {a : RowN N G} (row : Full c r a d)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (x : Nat → Nat) (fit : ∀ j, j≤c → x j≤N)
    (apart : ∀ i j, i<j → j≤c → x i+r<x j) :
    ∀ j, j≤c → a.f (x j)=mul d j+a.f (x 0) :=
  coveredChain row.1 row.2.2.1.1 (fun x hx => by
    obtain ⟨i,hi,e⟩ := (row.2.2.2.1 x).mp hx
    exact ⟨i,by rw [←row.2.1]; exact hi,e⟩) inj x fit apart

private theorem phase {a : RowN N G} (row : Full c r a d)
    (rect : (r+1)*(c+1)=N+1) (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (start s : Nat) (order : start≤s) (sr : s≤r) (j : Nat) (pos : 0<j) (jc : j≤c) :
    a.f ((r+1)*j+s)=mul d j+a.f start := by
  let x := fun i => if i=0 then start else (r+1)*i+s
  have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
  have fit (i : Nat) (ic : i≤c) : x i≤N := by
    have := Nat.mul_le_mul_left (r+1) ic
    unfold x
    split <;> omega
  have sep (i j : Nat) (ij : i<j) (_ : j≤c) : x i+r<x j := by
    have space := Nat.mul_le_mul_left (r+1) ij
    rw [Nat.mul_succ] at space
    simp only [x,if_neg (by omega : j≠0)]
    split <;> omega
  simpa [x,show j≠0 by omega] using regularChain row inj x fit sep j jc

/-- Every code table of a full row is the translated floor quantizer on
    every input, including positions strictly between the nominal samples. -/
theorem fullTable {a : RowN N G} (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j) (row : Full c r a d)
    (x : Nat) (fit : x≤N) : a.f x=mul d (x/(r+1))+a.f 0 := by
  let k := x/(r+1)
  let s := x%(r+1)
  have decomp : (r+1)*k+s=x := Nat.div_add_mod _ _
  have sr : s≤r := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have kc : k≤c := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<r+1)).mpr
    (by rw [Nat.mul_comm (c+1),rect]; omega))
  by_cases zero : k=0
  · have left := phase row rect inj 0 s (by omega) sr 1 (by decide) (by omega)
    have right := phase row rect inj s s (Nat.le_refl _) sr 1 (by decide) (by omega)
    have same := RegisterLower.cancel _ _ _ (right.symm.trans left)
    change a.f x=mul d k+a.f 0
    rw [zero] at decomp ⊢
    simp only [Nat.mul_zero,Nat.zero_add] at decomp
    simpa [←decomp,mul,zero_add] using same
  · have h := phase row rect inj 0 s (Nat.zero_le _) sr k (Nat.pos_of_ne_zero zero) kc
    rwa [decomp] at h

/-- The reference input may be chosen zero in every coordinate. -/
theorem fullPathFromZero {l : List (RowN N G)} (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (all : ∀ a ∈ l, Full c r a d) (k : Nat) (hk : k≤c*l.length) :
    Raw l (mul d k) (r*l.length+(r+1)*k) 0 := by
  induction l generalizing k with
  | nil =>
    have z : k=0 := by simpa using hk
    subst k
    simpa [mul] using (Raw.nil (N:=N) (G:=G))
  | cons a l ih =>
    let j := min c k
    have jle : j≤c := Nat.min_le_left _ _
    have jk : j≤k := Nat.min_le_right _ _
    have tail : k-j≤c*l.length := by
      simp only [List.length_cons,Nat.mul_succ] at hk
      unfold j
      omega
    have path := ih (fun a ha => all a (by simp [ha])) (k-j) tail
    have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
    have upper := Nat.mul_le_mul_left (r+1) jle
    have fit : (r+1)*j+r≤N := by omega
    have val := fullTable hc rect inj (all a (by simp)) _ fit
    rw [Nat.mul_add_div (Nat.zero_lt_succ r),Nat.div_eq_of_lt (Nat.lt_succ_self r),Nat.add_zero] at val
    simp only [Nat.add_zero] at val
    have res := Raw.cons fit (Nat.zero_le N) val path
    rw [←mul_add,Nat.add_sub_of_le jk,Nat.zero_add] at res
    have split := Nat.mul_add (r+1) j (k-j)
    rw [Nat.add_sub_of_le jk] at split
    simp only [List.length_cons,Nat.mul_succ]
    rwa [show (r+1)*j+r+(r*l.length+(r+1)*(k-j))=r*l.length+r+(r+1)*k by omega] at res

theorem fullPath {N c r : Nat} {G : Type} [Group G] {l : List (RowN N G)} {d : G}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (all : ∀ a ∈ l, Full c r a d) (k : Nat) (hk : k≤c*l.length) :
    ∃ u v, Raw l (mul d k) u v ∧ u=v+(r*l.length+(r+1)*k) :=
  ⟨_,0,fullPathFromZero hc rect inj all k hk,(Nat.zero_add _).symm⟩

#print axioms fullTable
#print axioms fullPathFromZero
#print axioms fullPath
end Slope

import ReserveCyclic

/-! A two-unit gap for the sum of two saturated ordered rows. -/
namespace Slope.Grid
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
variable {N : Nat} {G : Type} [Group G] {a b : RowN N G}

theorem coherent (ha : Regular a) (ok : Compatible a b)
    (hit : B b (sample a 1)) (i : Nat) (hi : i≤q a) :
    sample a i=mul (sample a 1) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i≤1
    · rcases Nat.eq_zero_or_pos i with rfl|pos
      · exact sampleZero a
      · rw [show i=1 by omega,mul,mul,rightZero]
    obtain ⟨j,hj,eq⟩ := sampleCover ha (forward ha (show 1<i by omega) hi).1
    have link := (delta_eq _ _ _).mp eq
    have lt : j<i := by
      by_cases le : i<j
      · exact False.elim (noBack ha ok le hj hit link.symm)
      by_cases same : j=i
      · subst j
        have z := cancel _ _ _ (link.symm.trans (rightZero _).symm)
        exact False.elim ((forward ha (show 0<1 by decide) (by omega)).2
          ((sampleZero _).trans z.symm))
      omega
    rw [add_comm,ih j lt (by omega)] at link
    change sample a i=mul (sample a 1) (j+1) at link
    by_cases next : j+1=i
    · rwa [next] at link
    have smaller : j+1<i := by omega
    exact False.elim ((forward ha smaller hi).2 ((ih _ smaller (by omega)).trans link.symm))

theorem aligned (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    (eq : sample a 1=sample b 1) : Pair a b := by
  have pa := coherent ha ok (eq.symm ▸ sampleMem hb (j:=1) (by have := qRange hb; omega))
  have pb := coherent hb (compatibleSwap ok)
    (eq ▸ sampleMem ha (j:=1) (by have := qRange ha; omega))
  unfold Pair
  have sub : ∀ x, plus (B a) (B b) x →
      x ∈ (List.range (q a+q b+1)).map (mul (sample a 1)) := by
    rintro _ ⟨u,v,hu,hv,rfl⟩
    obtain ⟨i,hi,rfl⟩ := sampleCover ha hu
    obtain ⟨j,hj,rfl⟩ := sampleCover hb hv
    exact List.mem_map.mpr ⟨i+j,List.mem_range.mpr (by omega),by rw [mul_add,pa i hi,pb j hj,eq]⟩
  simpa only [List.length_map,List.length_range] using shortCover _ _ sub

def step (a : RowN N G) (i : Nat) := delta (sample a (i+1)) (sample a i)

private theorem constantTail (ha : Regular a) {d : G}
    (tail : ∀ i, 1≤i → i<q a → step a i=d) : sample a 1=d := by
  have := qRange ha
  obtain ⟨k,hk,eq⟩ := sampleCover ha (forward ha (show 1<2 by decide) (by omega)).1
  have e : d=sample a k := (tail 1 (by omega) (by omega)).symm.trans eq
  by_cases z : k=0
  · subst k
    have wrong := (delta_eq _ _ _).mp eq
    rw [sampleZero,zero_add] at wrong
    exact False.elim ((forward ha (show 1<2 by decide) (by omega)).2 wrong.symm)
  by_cases one : k=1
  · rw [one] at e; exact e.symm 
  have shift := (delta_eq _ _ _).mp (tail (k-1) (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega),←e] at shift
  have v := cancel _ _ _ (shift.symm.trans (rightZero _).symm)
  exact False.elim ((forward ha (show 0<k-1 by omega) (by omega)).2
    ((sampleZero _).trans v.symm))

def box (a b : RowN N G) (i j : Nat) (x : G) :=
  ∃ u v, u≤i ∧ v≤j ∧ x=sample a u+sample b v

private theorem subbox {i j k l : Nat} (ik : i≤k) (jl : j≤l) (x : G) :
    box a b i j x → box a b k l x := by
  rintro ⟨u,v,hu,hv,rfl⟩
  exact ⟨u,v,by omega,by omega,rfl⟩

private theorem corner (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {i j k l : Nat} (ik : i≤k) (jl : j≤l) (larger : i+j<k+l) (ka : k≤q a) (lb : l≤q b) :
    ¬box a b i j (sample a k+sample b l) := by
  rintro ⟨u,v,hu,hv,e⟩
  by_cases eq : k=u
  · subst k
    exact (forward hb (show v<l by omega) lb).2 (cancel _ _ _ e).symm
  by_cases eq' : l=v
  · subst l
    exact (forward ha (show u<k by omega) ka).2 (cancelR _ _ _ e).symm
  apply noBack ha ok (show u<k by omega) ka (forward hb (show v<l by omega) lb).1
  apply cancelR _ _ (sample b v)
  rw [add_assoc,delta_spec,e]

private theorem extend (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {i j k l : Nat} (ik : i≤k) (jl : j≤l) (ka : k≤q a) (lb : l≤q b) :
    card (box a b i j)+k+l ≤ card (box a b k l)+i+j := by
  have row : card (box a b i j)+k ≤ card (box a b k j)+i := by
    induction k with
    | zero => rw [show i=0 by omega]; omega
    | succ k ih =>
      by_cases eq : i=k+1
      · rw [eq]; omega
      have := ih (by omega) (by omega)
      have := inc (subbox (show k≤k+1 by omega) (Nat.le_refl j))
        (corner ha hb ok (show k≤k+1 by omega) (Nat.le_refl j) (by omega) ka (by omega))
        ⟨_,_,Nat.le_refl _,Nat.le_refl _,rfl⟩
      omega
  induction l with
  | zero => have e : j=0 := by omega
            subst j; omega
  | succ l ih =>
    by_cases eq : j=l+1
    · subst j; omega
    have := ih (by omega) (by omega)
    have := inc (subbox (Nat.le_refl k) (show l≤l+1 by omega))
      (corner ha hb ok (Nat.le_refl k) (show l≤l+1 by omega) (by omega) ka lb)
      ⟨_,_,Nat.le_refl _,Nat.le_refl _,rfl⟩
    omega

private theorem square (ha : Regular a) (hb : Regular b) (ok : Compatible a b)
    {i j : Nat} (ia : i<q a) (jb : j<q b) (ne : step a i≠step b j) :
    card (box a b i j)+3≤card (box a b (i+1) (j+1)) := by
  let A := box a b i j
  let U := fun x => A x ∨ x=sample a (i+1)+sample b j
  let V := fun x => U x ∨ x=sample a i+sample b (j+1)
  have sx := corner ha hb ok (Nat.le_succ i) (Nat.le_refl j) (by omega) ia (by omega)
  have sy := corner ha hb ok (Nat.le_refl i) (Nat.le_succ j) (by omega) (by omega) jb
  have one := inc (A:=A) (B:=U) (fun _ h => Or.inl h) sx (Or.inr rfl)
  have two : ¬U (sample a i+sample b (j+1)) := by
    rintro (bad|eq)
    · exact sy bad
    apply ne
    apply (delta_eq _ _ _).mpr
    apply cancelR _ _ (sample b j)
    unfold step
    rw [←eq,add_assoc,add_comm (sample a i) (sample b j),←add_assoc,delta_spec,add_comm]
  have more := inc (A:=U) (B:=V) (fun _ h => Or.inl h) two (Or.inr rfl)
  have fin : ¬V (sample a (i+1)+sample b (j+1)) := by
    rintro ((bad|eq)|eq)
    · exact corner ha hb ok (Nat.le_succ i) (Nat.le_succ j) (by omega) ia jb bad
    · exact (forward hb (Nat.lt_succ_self j) jb).2 (cancel _ _ _ eq).symm
    · exact (forward ha (Nat.lt_succ_self i) ia).2 (cancelR _ _ _ eq).symm
  have sub : ∀ x, V x → box a b (i+1) (j+1) x := by
    rintro x ((hx|rfl)|rfl)
    · exact subbox (by omega) (by omega) _ hx
    · exact ⟨i+1,j,by omega,by omega,rfl⟩
    · exact ⟨i,j+1,by omega,by omega,rfl⟩
  have := inc sub fin ⟨i+1,j+1,by omega,by omega,rfl⟩
  unfold A at one
  omega

theorem gap (ha : Regular a) (hb : Regular b) (ok : Compatible a b) (bad : ¬ Pair a b) :
    q a+q b+3≤card (plus (B a) (B b)) := by
  have first : step a 0≠step b 0 := by
    have init (c : RowN N G) : step c 0=sample c 1 :=
      (delta_eq _ _ _).mpr (by rw [sampleZero,rightZero])
    rw [init,init]
    exact fun e => bad (aligned ha hb ok e)
  have ra := qRange ha
  have rb := qRange hb
  have later : ∃ i j, 1≤i ∧ i<q a ∧ 1≤j ∧ j<q b ∧ step a i≠step b j := by
    apply Classical.byContradiction
    intro no
    have eq (i j) (hi : 1≤i) (ia : i<q a) (hj : 1≤j) (jb : j<q b) :
        step a i=step b j := Classical.byContradiction (fun ne => no ⟨i,j,hi,ia,hj,jb,ne⟩)
    have ea := constantTail (d:=step b 1) ha (fun i lo hi => eq i 1 lo hi (by omega) (by omega))
    have eb := constantTail (d:=step a 1) hb
      (fun j lo hi => (eq 1 j (by omega) (by omega) lo hi).symm)
    exact bad (aligned ha hb ok (by rw [ea,eb,eq 1 1 (by omega) (by omega) (by omega) (by omega)]))
  obtain ⟨i,j,hi,ia,hj,jb,ne⟩ := later
  have z := positive (A:=box a b 0 0) ⟨0,0,by omega,by omega,by rw [sampleZero,sampleZero,zero_add]⟩
  have init : card (box a b 0 0)+3≤card (box a b 1 1) := square ha hb ok (by omega) (by omega) first
  have := extend ha hb ok hi hj (by omega) (by omega)
  have := square ha hb ok ia jb ne
  have := extend ha hb ok (show i+1≤q a from ia) (show j+1≤q b from jb) (by omega) (by omega)
  have sub : card (box a b (q a) (q b))≤card (plus (B a) (B b)) := by
    apply mono
    rintro _ ⟨u,v,hu,hv,rfl⟩
    exact ⟨_,_,sampleMem ha hu,sampleMem hb hv,rfl⟩
  omega

theorem rise {l : List (RowN N G)} (ha : Regular a) (hb : Regular b)
    (s : Safe (a::b::l)) (bad : ¬Pair a b) :
    q a+q b+2+card (Reach l)≤card (Reach (a::b::l)) := by
  have h := gap ha hb (compatibleOfSafe (safe_head (l:=[a,b]) (r:=l) s)) bad
  have v := grow (l:=[a,b]) (r:=l) s
  change card (Reach [a,b])+card (Reach l)≤card (Reach (a::b::l))+1 at v
  have sub : card (plus (B a) (B b))≤card (Reach [a,b]) := by
    apply mono
    rintro x ⟨u,w,hu,hw,e⟩
    exact joinReach [a] [b] _ ⟨u,w,oneReach _ _ hu,oneReach _ _ hw,e⟩
  omega

#print axioms gap
#print axioms rise
end Slope.Grid

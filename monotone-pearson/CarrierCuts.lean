import CarrierScale
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}

open MarginRows

def Pieces (x : Seq) (n k : Nat) :=
  ∃ c : List Nat, c.length≤k ∧ ∀ i, 0<i → i<n → x i≠x (i-1) → i∈c

theorem Pieces.segments (h : Pieces x n k) : Segments x n k := by
  obtain ⟨c,sz,f⟩ := h
  refine ⟨c,sz,?_⟩
  intro i lo hi nz
  by_cases same : x i=x (i-1)
  · right
    apply f _ (by omega) (by omega)
    intro next
    apply nz
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    simp at same next
    simp [d2,d,prev,same,next]
  exact .inl (f _ (by omega) hi same)

theorem Pieces.together (h : Pieces x n k) (g : Pieces (shift x n) m r) :
    Pieces x (n+m) (k+r+1) := by
  obtain ⟨c,sz,f⟩ := h
  obtain ⟨b,s',t⟩ := g
  refine ⟨n::(c++b.map (fun i => n+i)),by simp; omega,?_⟩
  intro i lo hi ne
  rcases Nat.lt_trichotomy i n with u|u|u
  · simp [f i lo u ne]
  · simp [u]
  have e : i-n∈b := t _ (by omega) (by omega) (by
    unfold shift
    rwa [Nat.add_sub_of_le (by omega),show n+(i-n-1)=i-1 by omega])
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_map.mpr ⟨_,e,by omega⟩))

theorem edge (hp : 0<P) (lo : 0<i) (hi : i<n*P)
    (ne : series A P U a i≠series A P U a (i-1)) :
    i/P<n ∧ (i%P=0 ∨ i%P=1 ∨ i%P=A) := by
  refine ⟨(Nat.div_lt_iff_lt_mul hp).mpr hi,?_⟩
  have lt := Nat.mod_lt i hp
  apply Classical.byContradiction
  intro out
  have eq : i-1=i/P*P+(i%P-1) := by
    have h := Nat.div_add_mod i P
    rw [Nat.mul_comm P] at h
    omega
  apply ne
  rw [eq,atPeriod hp (by omega),series,if_neg (show i%P≠0 by omega),if_neg (show i%P-1≠0 by omega)]
  split <;> split <;> first | rfl | omega

theorem gapCuts (hp : 0<P) (fit : S<n*P)
    (pad A : Nat) (U : Int) (a : Seq) :
    Pieces (gapText S pad (series A P U a)) (n*P+pad-1) (6*n+2) := by
  let line := fun j => (List.range n).map (fun i => i*P+j)
  let all := line 0++line 1++line A
  have mem (i) (lo : 0<i) (hi : i<n*P)
      (ne : series A P U a i≠series A P U a (i-1)) : i∈all := by
    obtain ⟨lt,s⟩ := edge hp lo hi ne
    have eq := Nat.div_add_mod i P
    rw [Nat.mul_comm P] at eq
    have get (j) (hit : i%P=j) : i∈line j :=
      List.mem_map.mpr ⟨i/P,List.mem_range.mpr lt,by omega⟩
    rcases s with x|x|x <;> simp [all,get _ x]
  refine ⟨S::(S+pad)::(all.map (·-1)++all.map (fun i => i+pad-1)),by simp [all,line]; omega,?_⟩
  intro i lo hi ne
  by_cases u : i=S
  · simp [u]
  by_cases v : i=S+pad
  · simp [v]
  simp only [List.mem_cons,List.mem_append]
  right; right
  unfold gapText at ne
  by_cases small : i<S
  · rw [if_pos small,if_pos (by omega),Nat.sub_add_cancel (by omega)] at ne
    exact .inl (List.mem_map.mpr ⟨i+1,mem _ (by omega) (by omega) (by simpa using ne),by omega⟩)
  rw [if_neg small,if_neg (show ¬i-1<S by omega)] at ne
  by_cases mid : i<S+pad
  · rw [if_pos mid,if_pos (by omega)] at ne; contradiction
  rw [if_neg mid,if_neg (by omega),Nat.sub_add_cancel (by omega)] at ne
  exact .inr (List.mem_map.mpr ⟨i+1-pad,mem _ (by omega) (by omega) (by
    rwa [show i+1-pad-1=i-pad by omega]),by omega⟩)

namespace Data
variable (d : Data)

theorem textCuts (fit : d.Fits) (pos : 0<d.carrier) (rp : 0<d.rounds) :
    Pieces d.text (d.width+(d.rounds*d.period-1)) (6*(d.span+d.rounds)+2) := by
  have hp : 0<d.period := by have := fit.some; have := fit.large; omega
  have len := Nat.mul_pos pos hp
  have rp' := Nat.mul_pos (show 0<d.rounds by omega) hp
  rw [show d.width+(d.rounds*d.period-1)=(d.span+d.rounds)*d.period+d.padding-1 by
    rw [fit.layout,Nat.add_mul]; omega]
  apply gapCuts hp
  rw [Nat.add_mul]
  unfold span
  rw [Nat.add_mul]; omega

theorem groupedCuts {J q c : Nat} (fit : d.Fits)
    (groups : Pieces d.base d.carrier J)
    (part : Pieces d.template (d.rounds*d.period+d.padding) c)
    (tail : ∀ l, q≤l → l<d.carrier → d.ripple l=0) :
    Pieces d.template d.width (c+(J+q*d.period)+1) := by
  let P := d.period
  let s := d.rounds*P+d.padding
  let n := d.carrier*P
  have hp : 0<P := by have := fit.some; have := fit.large; unfold P; omega
  have len : d.width=s+n := by
    unfold s n P
    rw [fit.layout,span,Nat.add_mul]; omega
  rw [len]
  apply part.together
  obtain ⟨jumps,js,mem⟩ := groups
  let cuts := jumps.map (fun l => n-l*P)
  refine ⟨cuts++(List.range (q*P)).map (fun i => n-1-i),by simp [cuts,P]; omega,?_⟩
  intro i lo hi ne
  let u := n-1-i
  have eq : i=n-1-u := by unfold u; change i<n at hi; omega
  by_cases first : u<q*P
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨u,List.mem_range.mpr first,eq.symm⟩)
  have prev : u+1<n := by unfold u; change i<n at hi; omega
  have showAt (j : Nat) (hj : j<n) (big : q*P≤j) :
      shift d.template s (n-1-j)=d.base (j/P) := by
    have lt := (Nat.div_lt_iff_lt_mul hp).mpr hj
    have le := (Nat.le_div_iff_mul_le hp).mpr big
    have h := fit.pattern.2 (j/P) (j%P) lt (Nat.mod_lt _ hp)
    change d.template (s+n-1-(j/P*P+j%P))=_ at h
    rw [Nat.mul_comm (j/P),Nat.div_add_mod,tail _ le lt,Int.mul_zero,Int.add_zero] at h
    rwa [shift,show s+(n-1-j)=s+n-1-j by omega]
  have z : u/P≠(u+1)/P := by
    intro same
    apply ne
    have a := showAt u (by omega) (by omega)
    have b := showAt (u+1) prev (by omega)
    rw [←eq,same] at a
    rw [show n-1-(u+1)=i-1 by omega] at b
    exact a.trans b.symm
  have mult : (u+1)/P*P=u+1 := by
    have small := Nat.div_mul_le_self (u+1) P
    apply Nat.le_antisymm small
    by_cases h : (u+1)/P*P≤u
    · have := (Nat.le_div_iff_mul_le hp).mpr h
      have := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self u P) (show u≤u+1 by omega))
      omega
    omega
  have a := showAt u (by omega) (by omega)
  have b := showAt (u+1) prev (by omega)
  rw [←eq] at a
  rw [show n-1-(u+1)=i-1 by omega] at b
  have lt := (Nat.div_lt_iff_lt_mul hp).mpr prev
  have pos : 0<(u+1)/P := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at mult
    omega
  have al : u/P=(u+1)/P-1 := by
    have ht := Nat.div_add_mod u P
    have bound := Nat.mod_lt u hp
    have l := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self u P) (show u≤u+1 by omega))
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_gt
    intro wrong
    have := Nat.mul_le_mul_right P (show u/P+2≤(u+1)/P by omega)
    rw [Nat.add_mul,Nat.mul_comm (u/P)] at this
    omega
  have hit : (u+1)/P∈jumps := by
    apply mem _ (by omega) lt
    intro same
    rw [al] at a
    exact ne (a.trans (b.trans same).symm)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hit,by rw [mult]; omega⟩)

theorem patternCuts {q c : Nat} (fit : d.Fits)
    (part : Pieces d.template (d.rounds*d.period+d.padding) c)
    (tail : ∀ l, q≤l → l<d.carrier → d.ripple l=0) :
    Pieces d.template d.width (c+(d.carrier+q*d.period)+1) := by
  apply d.groupedCuts fit _ part tail
  exact ⟨List.range d.carrier,by simp,fun i _ hi _ => List.mem_range.mpr hi⟩

#print axioms textCuts
#print axioms groupedCuts
#print axioms patternCuts
end Data
end Carrier

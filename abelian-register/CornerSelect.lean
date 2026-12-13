import Corner

namespace Slope.Corner
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

private def fee (p : Corner N) := p.a*p.jump-p.b
private def cost (p : Corner N) := p.a*(p.r+1)
private noncomputable def floorPrice (p : Corner N) (a : RowN N G) := p.P-p.b*q a

private theorem price (p : Corner N) (a : RowN N G) : floorPrice p a≤p.a*a.r := by
  have h := p.support a.r (by have := a.len; have := a.fit; omega)
  have b := Nat.mul_le_mul_left p.b (basicLevels a)
  unfold floorPrice P
  omega

/-- The selected row can pay for every missing width at the chosen corner. -/
private theorem fullPrice (p : Corner N) {n : Nat} (small : n<p.c) :
    p.P+fee p*(p.c-n)+cost p*n ≤ p.b*n+p.a*N := by
  let u := p.c-n-1
  have c : p.c=n+(u+1) := by unfold u; omega
  have gap : p.c-n=u+1 := by omega
  have more := Nat.mul_le_mul_right u p.fits
  have center := p.factor
  rw [c,Nat.mul_add,Nat.mul_succ] at center
  have un : p.r+p.jump*(p.c-n)+(p.r+1)*n ≤ N := by
    rw [gap,Nat.mul_succ]
    omega
  have scaled := Nat.mul_le_mul_left p.a un
  simp only [Nat.mul_add,←Nat.mul_assoc] at scaled
  have credit : fee p*(p.c-n)+p.b*(p.c-n)=p.a*p.jump*(p.c-n) := by
    rw [←Nat.add_mul,fee,Nat.sub_add_cancel p.cheap]
  have widths : p.b*p.c=p.b*n+p.b*(p.c-n) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt small)]
  unfold P cost
  simp only [Nat.mul_add]
  omega

private theorem select (p : Corner N) {l : List (RowN N G)} {w : Nat} {d : G}
    (h : Widths d l w) (k : Nat) (hk : k=0 ∨ w+k≤p.c*l.length) :
    ∃ hi rest, l.Perm (hi++rest) ∧ hi.length≤k ∧ Dual.useful p.c d l=Dual.useful p.c d rest ∧
    ∃ z, z≤(p.c-1)*hi.length ∧
      p.P*l.length+fee p*k+cost p*z≤p.b*w+(p.a*N)*hi.length+total (floorPrice p) rest ∧
      ∃ u v, Path hi (mul d z) u v ∧ v+N*hi.length≤u := by
  classical
  induction h generalizing k with
  | nil =>
    have zero : k=0 := by simpa using hk
    subst k
    exact ⟨[],[],List.Perm.refl _,by simp,rfl,0,by simp,by simp [total],0,0,.nil,by simp⟩
  | @cons a l n w low cap more ih =>
    rw [List.length_cons,Nat.mul_succ] at hk
    have splitCount (s : List (RowN N G)) : Dual.useful p.c d (a::s)=
        (if Straight a d ∧ p.c≤q a then 1 else 0)+Dual.useful p.c d s := rfl
    by_cases take : n<p.c ∧ 0<k
    · obtain ⟨hi,r,per,size,same,z,zc,budget,u,v,t,qv⟩ := ih (k-(p.c-n)) (by omega)
      obtain ⟨i,le,step⟩ := fullStep a d n cap
      have no : ¬(Straight a d ∧ p.c≤q a) := by omega
      refine ⟨a::hi,r,per.cons _,by simp only [List.length_cons]; omega,
        by simp [splitCount,no,same],i+z,by rw [List.length_cons,Nat.mul_succ]; omega,
        ?_,N+u,0+v,?_,?_⟩
      · have localCost := fullPrice p take.1
        have kcost := Nat.mul_le_mul_left (fee p) (show k≤(k-(p.c-n))+(p.c-n) by omega)
        have forwardCost := Nat.mul_le_mul_left (cost p) le
        rw [Nat.mul_add] at kcost
        simp only [List.length_cons,Nat.mul_succ,Nat.mul_add]
        omega
      · rw [mul_add]
        exact Path.cons step t
      · rw [List.length_cons,Nat.mul_succ]
        omega
    · obtain ⟨hi,r,per,size,same,z,zc,budget,u,v,t,qv⟩ := ih k (by omega)
      refine ⟨hi,a::r,(per.cons a).trans List.perm_middle.symm,size,
        by simp only [splitCount,same],z,zc,?_,u,v,t,qv⟩
      change p.P*(l.length+1)+fee p*k+cost p*z≤
        p.b*(n+w)+(p.a*N)*hi.length+((p.P-p.b*q a)+total (floorPrice p) r)
      have b := Nat.mul_le_mul_left p.b low
      rw [Nat.mul_succ,Nat.mul_add]
      omega

private theorem reversePath (p : Corner N) (d : G) (l : List (RowN N G)) (i : Nat)
    (room : i≤Dual.useful p.c d l) :
    ∃ u v, Path l (mul (-d) i) u v ∧ total (floorPrice p) l+p.a*v≤p.a*u+cost p*i := by
  classical
  induction l generalizing i with
  | nil =>
    have : i=0 := Nat.eq_zero_of_le_zero room
    subst i
    exact ⟨0,0,.nil,by simp [total]⟩
  | cons a l ih =>
    have cnt : Dual.useful p.c d (a::l)=
      (if Straight a d ∧ p.c≤q a then 1 else 0)+Dual.useful p.c d l := rfl
    rw [cnt] at room
    by_cases enough : i≤Dual.useful p.c d l
    · obtain ⟨u,v,path,fit⟩ := ih i enough
      have step : Step a 0 a.hi a.lo :=
        ⟨a.fit,by have := a.len; have := a.fit; omega,by simpa only [zero_add] using a.eq⟩
      have walk := Path.cons step path
      rw [zero_add] at walk
      refine ⟨_,_,walk,?_⟩
      change floorPrice p a+total (floorPrice p) l+p.a*(a.lo+v)≤p.a*(a.hi+u)+cost p*i
      have pa := price p a
      simp only [a.len,Nat.mul_add]
      omega
    · by_cases active : Straight a d ∧ p.c≤q a
      · rw [if_pos active] at room
        cases i with
        | zero => omega
        | succ i =>
          obtain ⟨u,v,path,fit⟩ := ih i (by omega)
          obtain ⟨x,y,step,cheap⟩ := active.1.2.1
          refine ⟨_,_,Path.cons step path,?_⟩
          have large := Nat.mul_le_mul_left p.b active.2
          have f : floorPrice p a≤p.a*p.r := by unfold floorPrice P; omega
          have shift := Nat.mul_le_mul_left p.a cheap
          rw [Nat.mul_succ] at shift
          change floorPrice p a+total (floorPrice p) l+p.a*(y+v)≤p.a*(x+u)+cost p*(i+1)
          simp only [Nat.mul_add,Nat.mul_succ]
          have unit : cost p=p.a*p.r+p.a := Nat.mul_succ _ _
          omega
      · rw [if_neg active] at room
        omega

private theorem negMult (d : G) (i : Nat) : mul d i+mul (-d) i=0 := by
  induction i with
  | zero => exact zero_add _
  | succ i ih =>
    change (d+mul d i)+(-d+mul (-d) i)=0
    rw [add_assoc,←add_assoc (mul d i),add_comm (mul d i) (-d),add_assoc (-d),ih,
      RegisterLower.rightZero,add_comm,neg_add]

private theorem pathAppend {a b : List (RowN N G)} {g h : G} {p q x y : Nat}
    (left : Path a g p q) (right : Path b h x y) :
    Path (a++b) (g+h) (p+x) (q+y) := by
  induction left with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add] using right
  | cons step _ ih =>
    simpa only [List.cons_append,add_assoc,Nat.add_assoc] using Path.cons step ih

theorem lower (p : Corner N) {l : List (RowN N G)} {w k D : Nat} {d : G}
    (h : Widths d l w) (hk : w+k≤p.c*l.length) (v : Valid l D)
    (hh : (p.c-1)*k≤Dual.useful p.c d l) : p.r*l.length+p.jump*k≤2*D := by
  obtain ⟨hi,r,perm,size,same,z,zc,budget,u,s,leading,gain⟩ := select p h k (Or.inr hk)
  have maxCost := Nat.mul_le_mul_left (p.c-1) size
  obtain ⟨x,y,trailing,loss⟩ := reversePath p d r z (by omega)
  have walk := pathAppend leading trailing
  rw [negMult] at walk
  have bound := Nat.mul_le_mul_left p.a (valid_perm perm v _ _ walk)
  have lead := Nat.mul_le_mul_left p.a gain
  have widths := Nat.mul_le_mul_left p.b hk
  have feeEq : fee p*k+p.b*k=p.a*p.jump*k := by
    rw [←Nat.add_mul,fee,Nat.sub_add_cancel p.cheap]
  unfold P at budget
  simp only [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc] at budget lead bound widths
  apply Nat.le_of_mul_le_mul_left _ p.apos
  simp only [Nat.mul_add,←Nat.mul_assoc]
  omega

#print axioms lower
end Slope.Corner

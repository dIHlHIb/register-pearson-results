import MixedModel
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem replace (h : Good p (a::l)) (f : Free e n) (z : a.set=ray e n) :
    Good (List.replicate n e++p) l ∧ joint (List.replicate n e++p) l=joint p (a::l) := by
  obtain ⟨u,v⟩ := goodCons.mp h
  rw [z] at v
  have t := (groupSafe (origin e n) (member l) (bottom p)).mpr ⟨v,u.2.2⟩
  rw [plusSwap] at t
  obtain ⟨s,g⟩ := (groupSafe (member l) (origin e n) (bottom p)).mp
    ⟨t.1, (v.sub (subLeft _ (bottom p))).symm⟩
  refine ⟨⟨guardApp.mpr ⟨validCopies f,u.1,by rw [copies]; exact g⟩,u.2.1,?_⟩,?_⟩
  · rw [app,copies]; exact s
  rw [cons,z]; unfold joint; rw [app,copies,←assoc,←assoc,plusSwap (reach l)]

theorem copiesWeights (v : Weights d (List.replicate n e++p) m)
    (f : Free d L) (le : m≤L) (b : mul d k=e) (kp : k≤L) :
    ∃ j, Weights d p j ∧ m=n*k+j := by
  induction n generalizing m with
  | zero => exact ⟨m,v,by simp⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at v
    cases v with
    | @cons i J _ _ pi z w =>
      have w1 : i=k := f.inj (by omega) kp (z.symm.trans b.symm)
      obtain ⟨j,h,t⟩ := ih w (by omega)
      exact ⟨j,h,by rw [Nat.succ_mul]; omega⟩

theorem factorWeights (v : Weights d (List.replicate n e++p) m)
    (f : Free d L) (le : m≤L) (b : 0<n) :
    ∃ k j, 0<k ∧ e=mul d k ∧ Weights d p j ∧ m=n*k+j := by
  have firstCoef : ∃ k, 0<k ∧ e=mul d k ∧ k≤m := by
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append] at v
      cases v with
      | @cons i _ _ _ pi z _ => exact ⟨i,pi,z,by omega⟩
  obtain ⟨k,hk,e,lk⟩ := firstCoef
  obtain ⟨j,g,t⟩ := copiesWeights v f le e.symm (by omega)
  exact ⟨k,j,hk,e,g,t⟩

theorem artificial (z : a.set=ray e n) (mn : a.n≤n)
    (f : Free e (n+(n-a.n+1))) : Coords a e n := by
  let u := n-a.n+1
  have g : Free e (u+n) := by rw [Nat.add_comm]; exact f
  have low : Free e u := fun i h b => g i h (by omega)
  have ap : apart (ray e u) a.set := by rw [z]; exact apartRay g
  have eq : plus (ray e u) a.set=ray e (u+n) := by rw [z,plusRay]
  obtain ⟨w,c,p,s⟩ := extension low ap (by rw [eq,raySize g]; unfold u; omega)
  have a1 := congrArg card (eq.symm.trans s)
  rw [raySize g,raySize p] at a1
  rwa [show n=w by omega]


theorem restoreBound (z : a.set=ray e n) (q : Free e n)
    (eq : joint (List.replicate n e++p) l=joint p (a::l))
    (sm : card (joint p (a::l))≤a.n+2*(mass l+p.length))
    (lift : Lift (List.replicate n e++p) l) : Lift p (a::l) := by
  obtain ⟨d,i,j,v,w,f,s⟩ := lift
  have sz := rowSize a
  rw [z,raySize q] at sz
  have ma := a.long
  obtain ⟨k,r,kp,rfl,h,ik⟩ := factorWeights v f (by omega) (by omega)
  have rest : mass l≤j := by
    clear s
    clear f eq sm
    induction w with
    | nil => simp
    | @cons a n m l g _ ih =>
      obtain ⟨c,b,t,m,p⟩ := g
      have ge (u) (le : u≤a.n) : u≤c u := by
        induction u with
        | zero => omega
        | succ u ih =>
          have := m u _ (show u<u+1 by omega) le
          have := ih (by omega)
          omega
      have := ge a.n (by omega)
      rw [massCons]; omega
  rw [←eq,s,raySize f] at sm
  have hp := h.size
  have room : (n+(n-a.n+1))*k≤j+i := by
    have r1 := Nat.mul_le_mul_right (k-1) (show n-a.n+1≤n by omega)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at r1
    have r2 := Nat.mul_le_mul_left (n-a.n+1) kp
    have r3 := Nat.mul_le_mul_left n kp
    rw [Nat.mul_one] at r2 r3
    rw [Nat.add_mul]
    omega
  have long : Free (mul d k) (n+(n-a.n+1)) := by
    intro t b g
    rw [mulTimes]
    exact f _ (Nat.mul_pos b kp) (Nat.le_trans (Nat.mul_le_mul_right k g) room)
  have c := artificial z (by omega) long
  have ext := lettersApp (scale (lettersOne c) kp) w
  rw [eq] at s
  have ar : n*k+j+r=j+i := by omega
  exact ⟨d,r,n*k+j,h,ext,by rwa [ar],by rwa [ar]⟩

theorem restore (z : a.set=ray e n) (q : Free e n)
    (eq : joint (List.replicate n e++p) l=joint p (a::l))
    (sm : card (joint p (a::l))+2≤price p (a::l))
    (lift : Lift (List.replicate n e++p) l) : Lift p (a::l) := by
  rw [priceCons] at sm
  have := ceiling p l
  exact restoreBound z q eq (by omega) lift

#print axioms restore

end Mixed
end WordSum

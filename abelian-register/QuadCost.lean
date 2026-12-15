import QuadRank
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {d L N C P t D : Nat}

abbrev Bill (L d : Nat) (F : V G) := Budget 0 (fun _ => True) 1 L d F

theorem quadApprox (test : Few G m) (a : Bill L d F)
    (e : Nat → G) (fit : (m+2)*r≤N) :
    ∃ A, Lives e N r F A ∧ Bill L (d+3) (plusV F A) := by
  let W (B : V G) := ∃ A, Lives e N r F A ∧ Bill L (d+3) (plusV B A)
  have sm (B : V G) (t : Bill L (d+3) B) : W B :=
    ⟨nilV,fun _ s => by contradiction,by rwa [vn]⟩
  have cl : Closed W := by
    rintro B C ⟨A,u,v⟩ ⟨D,x,y⟩
    exact ⟨plusV A D,u.plus x,by rw [vshuffle];exact v.plus y⟩
  change W F
  apply Classical.byContradiction
  intro no
  obtain ⟨U,c,s,q,o,f,p⟩ := mark (sm _ Budget.zero) cl no
  have h : QuadRow c := by
    intro u v z
    funext x
    have a' := (((a.side (h:=z) trivial).side (h:=v) trivial).side (h:=u) trivial).move x
    exact Tag.off q o (s _ (sm _ a')) (markStep q (markStep q (markStep q p z) v) u x)
  obtain ⟨x,y,u,v,k⟩ := quadSpacing test h f e fit
  have t : W (tr (delta (e x) (e y)) F) :=
    ⟨tr (delta (e x) (e y)) F,fun z m => ⟨x,y,u,v,m⟩,by rw [cancelV];exact Budget.zero⟩
  have := Tag.off q o (s _ t) (p _)
  rw [k] at this;contradiction

def amount (N m i : Nat) := if i<2 then N/(i+1) else if i=2 then N/(m+2) else 0

theorem desc (N m i : Nat) : amount N m (i+1)≤amount N m i := by
  unfold amount
  split <;> split
  all_goals try split
  all_goals first | omega | exact Nat.div_le_div_left (by omega) (by omega) | exact Nat.zero_le _

theorem quadExtract (test : Few G m) (p : Bill L d F)
    (one : F 0=true) (e : Nat → G) (N : Nat) :
    ∃ i A, Lives e N (amount N m i) F A ∧ Bill L (d+i) A ∧ A 0=true := by
  let R (i : Nat) := ∃ A, Lives e N (amount N m i) F A ∧
    Bill L (d+(i+1)) (plusV F A) ∧ A 0=true
  have app (i : Nat) : ∃ A, Lives e N (amount N m i) F A ∧
      Bill L (d+(i+1)) (plusV F A) := by
    have ax : Panel (0:G) (fun _ => True) := fun y => ⟨0,y,trivial,.inr (zero_add _).symm⟩
    unfold amount
    split
    · exact panelApprox ax p e (by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _) (by omega)
    split
    · subst i
      exact quadApprox test p e (by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _)
    exact ⟨F,Lives.id,by rw [cancelV];exact Budget.zero⟩
  have endR : R 3 := ⟨F,Lives.id,by rw [cancelV];exact Budget.zero,one⟩
  obtain ⟨i,⟨A,l,u,a⟩,best⟩ := RegisterLower.least R 3 endR
  cases i with
  | zero =>
    have t := (p.plus (u.weaken (show d≤d+(0+1) by omega)))
    rw [←vassoc,cancelV,nv] at t
    exact ⟨0,A,l,t,a⟩
  | succ i =>
    obtain ⟨B,r,q⟩ := app i
    have v := (u.weaken (show d+(i+1)≤d+(i+1+1) by omega)).plus q
    rw [vshuffle,cancelV,nv] at v
    have no : B 0=false := Bool.eq_false_iff.mpr (fun x => by
      have := best i ⟨B,r,q,x⟩;omega)
    exact ⟨i+1,plusV A B,l.plus (r.weaken (desc _ _ _)),v,by simp [plusV,a,no]⟩

theorem quadSpend (test : Few G m)
    (price : ∀ i, C≤amount N m i+P*i)
    (e : Code G) (t : Nat) (p : Bill L d F) (one : F 0=true) :
    ∃ x y, Fits t N x ∧ Fits t N y ∧ F (delta (msg t e x) (msg t e y))=true ∧
      count t y+t*C+P*d≤count t x+P*L := by
  induction t generalizing d F with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ _ => by omega,fun _ _ => by omega,?_,?_⟩
    · rwa [delta,opposite]
    simp only [count,Nat.zero_mul,Nat.zero_add]
    exact Nat.mul_le_mul_left P (p.stop one)
  | succ t ih =>
    obtain ⟨i,A,alive,q,a⟩ := quadExtract test p one (e t) N
    obtain ⟨x,y,u,v,s,l⟩ := ih q a
    obtain ⟨c,b,fit,gap,eq⟩ := alive _ s
    refine ⟨extend t c x,extend t b y,extendFits u fit,extendFits v (by omega),?_,?_⟩
    · rwa [extend_msg,extend_msg,glue]
    rw [extendCount,extendCount,Nat.succ_mul]
    rw [Nat.mul_add] at l
    have := price i;omega


theorem quadLower (test : Few G m) (cap : ParityCap G k)
    (price : ∀ i, C≤amount N m i+P*i)
    (ok : Achieves G t N D) : t*C≤2*D+P*k := by
  classical
  obtain ⟨e,dec,result⟩ := ok
  let A (x : G) := decide (x=0)
  have init : Bill k 0 A := by
    intro p _ i bound
    by_cases j : 0<i
    · have z : dr (0:G) (traceX p A)=nilV := by funext x;simp [dr,plusV,tr,rightZero,nilV]
      exact kill (j:=1) z j
    have s : traceX p A=nilV := by
      funext y;exact Bool.eq_false_iff.mpr (fun h => by have := cap _ _ _ h;omega)
    rw [s,(powLin _ _).base]
  obtain ⟨x,y,u,a,s,l⟩ := quadSpend test price e t init (by simp [A])
  have eq : delta (msg t e x) (msg t e y)=0 := of_decide_eq_true s
  rw [delta_eq,zero_add] at eq
  have := Register.collision result x y u a eq
  rw [Nat.mul_zero] at l;omega

theorem quadLanes {W : List Nat} (price : ∀ i, C≤amount N W.length i+P*i)
    (ok : LaneWorks W t N D) : t*C≤2*D+P*slots W := by
  letI : Group (layout W).carrier := (layout W).group
  exact quadLower (laneTests W) (layoutCert W).1 price ok
#print axioms quadLower
#print axioms quadLanes

end RegisterLimit.Weighted

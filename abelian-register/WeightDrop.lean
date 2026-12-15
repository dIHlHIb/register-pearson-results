import WeightForce
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {L d N : Nat} {e : Nat → G}

/-- d is the part of the weighted degree already spent. -/
def Paid (g h : G) (w L d : Nat) (A : V G) :=
  (∀ i, L<d+i → powD g i A=nilV) ∧
  (∀ i, L<d+w+i → powD g i (dr h A)=nilV)

theorem Paid.stop (a : Paid g h w L d F) (one : F 0=true) : d≤L := by
  by_cases l : d≤L
  · exact l
  have e : F=nilV := a.1 0 (by omega)
  rw [e] at one;contradiction

theorem Paid.zero : Paid g h w L d nilV :=
  ⟨fun i _ => (powLin _ _).base,fun i _ => by rw [(drLin _).base,(powLin _ _).base]⟩

theorem Paid.weaken (p : Paid g h w L d F) (le : j≤d) : Paid g h w L j F :=
  ⟨fun _ u => p.1 _ (by omega),fun _ u => p.2 _ (by omega)⟩

theorem Paid.plus (p : Paid g h w L d F) (q : Paid g h w L d Q) :
    Paid g h w L d (plusV F Q) := by
  constructor
  · intro i u; rw [(powLin _ _).add,p.1 i u,q.1 i u,cancelV]
  intro i u;rw [(drLin _).add,(powLin _ _).add,p.2 i u,q.2 i u,cancelV]

theorem Paid.move (p : Paid g h w L d F) (x : G) : Paid g h w L d (tr x F) := by
  constructor
  · intro i u;rw [(powLin _ _).move,p.1 i u,(trLin _).base]
  intro i u;rw [(drLin _).move,(powLin _ _).move,p.2 i u,(trLin _).base]

theorem Paid.main (p : Paid g h w L d F) (j : Nat) :
    Paid g h w L (d+j) (powD g j F) := by
  constructor
  · intro i u;rw [←power];exact p.1 _ (by omega)
  intro i u;rw [(drLin _).pow,←power];exact p.2 _ (by omega)

theorem Paid.flag (p : Paid g h w L d F) (hh : h+h=0) :
    Paid g h w L (d+w) (dr h F) := by
  refine ⟨p.2,?_⟩
  intro i _;rw [twice hh,(powLin _ _).base]

/-- An over-approximation of the span. Only support containment is needed. -/
def Lives (e : Nat → G) (N r : Nat) (F A : V G) :=
  ∀ z, A z=true → ∃ x y, x≤N ∧ y+r≤x ∧ F (z+delta (e x) (e y))=true

theorem Lives.plus {A B : V G} (p : Lives e N r F A) (q : Lives e N r F B) :
    Lives e N r F (plusV A B) := by
  intro z t
  by_cases a : A z=true
  · exact p _ a
  apply q z
  simpa [plusV,Bool.eq_false_iff.mpr a] using t

theorem Lives.weaken {A : V G} (p : Lives e N r F A) (le : j≤r) : Lives e N j F A := by
  intro z t
  obtain ⟨x,y,hx,gap,s⟩ := p z t
  exact ⟨x,y,hx,by omega,s⟩

theorem Lives.id : Lives e N 0 F F := by
  intro z t
  exact ⟨0,0,by omega,by omega,by rwa [delta,opposite,rightZero]⟩

theorem approximate (ax : Axes g h) (hh : h+h=0) (p : Paid g h w L d F)
    (e : Nat → G) (fit : max j (2*(j-w))*r≤N) :
    ∃ A, Lives e N r F A ∧ Paid g h w (L) (d+j) (plusV F A) := by
  let W (B : V G) := ∃ A, Lives e N r F A ∧ Paid g h w L (d+j) (plusV B A)
  have sm (B : V G) (t : Paid g h w L (d+j) B) : W B :=
    ⟨nilV,fun _ s => by contradiction,by rwa [vn]⟩
  have cl : Closed W := by
    rintro B C ⟨A,u,v⟩ ⟨D,x,y⟩
    exact ⟨plusV A D,u.plus x,by rw [vshuffle];exact v.plus y⟩
  refine force ax hh (sm _ Paid.zero) cl e fit (fun x => sm _ ((p.main j).move x))
    (fun x => sm _ ((((p.flag hh).main (j-w)).move x).weaken (by omega))) ?_
  intro x y u v
  exact ⟨tr (delta (e x) (e y)) F,fun z t => ⟨x,y,u,v,t⟩,by rw [cancelV];exact Paid.zero⟩

def ranks (w i : Nat) := max (i+1) (2*(i+1-w))
def gapAt (N w i : Nat) := N / ranks w i

theorem smallerGap (N w i : Nat) : gapAt N w (i+1)≤gapAt N w i := by
  unfold gapAt ranks
  exact Nat.div_le_div_left (by omega) (by omega)

theorem extract (ax : Axes g h) (hh : h+h=0) (p : Paid g h w L d F)
    (one : F 0=true) (e : Nat → G) (N : Nat) :
    ∃ i A, Lives e N (gapAt N w i) F A ∧ Paid g h w L (d+i) A ∧ A 0=true := by
  let R (i : Nat) := ∃ A, Lives e N (gapAt N w i) F A ∧
    Paid g h w L (d+(i+1)) (plusV F A) ∧ A 0=true
  have app (i : Nat) := approximate (j:=i+1) ax hh p e (N:=N) (r:=gapAt N w i)
    (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have endR : R L := by
    obtain ⟨A,l,u⟩ := app L
    refine ⟨A,l,u,?_⟩
    have z : plusV F A=nilV := u.1 0 (by omega)
    rwa [←eqV z]
  obtain ⟨i,⟨A,l,u,a⟩,best⟩ := RegisterLower.least R L endR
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
    exact ⟨i+1,plusV A B,l.plus (r.weaken (smallerGap _ _ _)),v,by simp [plusV,a,no]⟩
#print axioms approximate
#print axioms extract

end RegisterLimit.Weighted

import BinaryRotation
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


open Pulses
variable {u v X S pad : Nat}

def mix (W u v : Nat) (A B : Int) : Seq :=
  fun j => A*tail W u j+B*wave W v j

theorem tailSum (size : u≤W) : total W (tail W u)=u := by
  have e := splitSum (W-u) u (tail W u)
  rw [Nat.sub_add_cancel size] at e
  have z : total (W-u) (tail W u)=0 := by
    apply emptySum
    intro i hi
    simp [tail,Nat.not_le.mpr hi]
  have h : total u (fun i => tail W u (W-u+i))=total u (fun _ => 1) := by
    apply congrSum; intro i hi; simp [tail]
  rw [e,z,h,Carrier.flat,Int.mul_one,Int.zero_add]

theorem orthogonal (size : u≤W) (small : v≤u) (even : v%2=0) :
    cov W (tail W u) (wave W v)=0 ∧
    cov W (tail W u) (tail W u)=(W:Int)*u-u*u ∧
    cov W (wave W v) (wave W v)=(W:Int)*v := by
  have p := Pulses.pattern (show v=2*(v/2) by omega) (W:=W) (by omega)
  have a : (fun j => tail W u j*wave W v j)=wave W v := by
    funext j
    unfold tail wave; (repeat' split) <;> first | omega | simp
  have b : (fun j => tail W u j*tail W u j)=tail W u := by
    funext j; unfold tail; split <;> simp
  simp only [cov,a,b,p.1,p.2,tailSum size,Int.mul_zero,Int.zero_mul,Int.sub_zero,and_self]

theorem linearRight (x : Seq) (W u v : Nat) (A B : Int) :
    cov W x (mix W u v A B)=A*cov W x (tail W u)+B*cov W x (wave W v) := by
  unfold cov mix
  simp only [Int.mul_add,Int.mul_left_comm (x _) A,Int.mul_left_comm (x _) B,
    Carrier.add,left,Int.mul_sub,Int.mul_left_comm (W:Int) A,Int.mul_left_comm (W:Int) B,
    Int.mul_left_comm (total W x) A,Int.mul_left_comm (total W x) B]
  omega

def mixNorm (W u v : Nat) (A B : Int) :=
  A*(A*((W:Int)*u-u*u))+B*(B*((W:Int)*v))

theorem norm (A B : Int) (size : u≤W) (small : v≤u) (even : v%2=0) :
    cov W (mix W u v A B) (mix W u v A B)=mixNorm W u v A B := by
  obtain ⟨a,b,c⟩ := orthogonal size small even
  rw [linearRight,symmetric W _ (tail W u),symmetric W _ (wave W v),
    linearRight,linearRight,symmetric W (wave W v) (tail W u),a,b,c]
  simp [mixNorm]

theorem mixCuts (A B : Int) : Pieces (mix W u v A B) W (v+1) := by
  refine ⟨(W-u)::(List.range v).map (fun j => W-v+j),by simp,?_⟩
  intro i hi le ne
  by_cases b : i=W-u
  · simp [b]
  have z : W-v≤i := by
    apply Nat.le_of_not_gt
    intro c
    apply ne
    simp only [mix,tail,wave,if_neg (show ¬W-v≤i by omega),
      if_neg (show ¬W-v≤i-1 by omega)]
    split <;> split <;> first | omega | simp
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i-(W-v),List.mem_range.mpr (by omega),Nat.add_sub_of_le z⟩)


structure Layout (W P X a L T pad q : Nat) : Prop where
  width : W=T*P+pad
  span : T=a+L
  runs : 0<a
  waveFit : q≤L
  pos : 0<X
  limit : X≤P
  even : P%2=0
  plateau : X%2=0

def sumX (P X T : Nat) (U : Int) := (T:Int)*(U+((P-X:Nat):Int))

def varX (W P X T : Nat) (U : Int) :=
  (W:Int)*(T*(U*U+((P-X:Nat):Int)))-sumX P X T U*sumX P X T U

def crossX (W P X L T q : Nat) (U A B z : Int) :=
  A*((W:Int)*sumX P X L U-sumX P X T U*((L*P:Nat):Int))+B*(W*(q*U*z))

theorem Layout.law (h : Layout W P X a L T pad q) (U A B : Int) (hi : i<a*P) :
    let x := stream (a*P) pad X P U
    let y := mix W (L*P) (q*P) A B
    cov W (shift x i) (shift x i)=varX W P X T U ∧
    cov W y y=mixNorm W (L*P) (q*P) A B ∧
    cov W (shift x i) y=crossX W P X L T q U A B (signed i) := by
  intro x y
  have wd := h.width
  rw [h.span,Nat.add_mul] at wd
  have fit : a*P≤T*P := by rw [h.span,Nat.add_mul]; omega
  have size : L*P≤W := by omega
  have sm := Nat.mul_le_mul_right P h.waveFit
  have even (k : Nat) : k*P%2=0 := by rw [Nat.mul_mod,h.even]; simp
  have m : total W (shift x i)=sumX P X T U := by
    have l := moment (U:=U) (pad:=pad) (Nat.le_of_lt hi) fit h.pos h.limit id rfl
    rw [h.width]
    simp only [id,Int.mul_one] at l; exact l
  have raw : total W (fun j => shift x i j*shift x i j)=
      (T:Int)*(U*U+((P-X:Nat):Int)) := by
    have l := moment (U:=U) (pad:=pad) (Nat.le_of_lt hi) fit h.pos h.limit
      (fun v => v*v) (by decide)
    rw [h.width]
    simp only [Int.mul_one] at l; exact l
  refine ⟨by rw [cov,raw,m]; rfl,norm A B size sm (even q),?_⟩
  have r : total W (fun j => shift x i j*tail W (L*P) j)=sumX P X L U :=
    tailDot (b:=a*P+pad) (by omega) (by omega) h.pos h.limit i
  let b := W-q*P
  have u : W=b+q*P := by unfold b; omega
  have z := even a
  have z := even L
  have z := even q
  have t : total W (fun j => shift x i j*wave W (q*P) j)=
      (q:Int)*U*signed i := spinDot (S:=a*P) (pad:=pad) u (by omega) h.pos h.limit h.plateau h.even (by omega) i
  have zero := (Pulses.pattern (show q*P=2*(q*P/2) by omega) (W:=W) (by omega)).1
  unfold y
  rw [linearRight,cov,cov,r,t,m,tailSum size,zero,Int.mul_zero,Int.sub_zero]
  rfl
#print axioms Layout.law
#print axioms mixCuts


/-- The two profile tests cover all starts, including windows crossing
the padding. These integer tests use a nonnegative rational threshold. -/
theorem Layout.certify (h : Layout W P X a L T pad q) (U A B p t : Int) (G : Nat)
    (guard : ∀ z, z=1 ∨ z= -1 →
      let E := varX W P X T U*mixNorm W (L*P) (q*P) A B
      let C := 6*crossX W P X L T q U A B z
      MarginGap.Gap G p t E C ∧ (MarginGap.test p t E C=true ↔ z=1)) :
    let x := stream (a*P) pad X P U
    let y := mix W (L*P) (q*P) A B
    let n := a*P-1
    n≤W ∧ Pieces x (W+n) (6*(T+a)+2) ∧ Pieces y W (q*P+1) ∧
      separated x y W n G p t ∧ outputs x y W n p t=a*P/2 ∧
      ∀ i, i≤n → varAt W x i=varX W P X T U := by
  intro x y n
  have pp := Nat.lt_of_lt_of_le h.pos h.limit
  have ap := Nat.mul_pos h.runs pp
  have fit : a*P≤T*P := by rw [h.span,Nat.add_mul]; omega
  have wd := h.width
  have active (i) (hi : i≤n) :
      MarginGap.Gap G p t (energy x y W i) (6*cov W (shift x i) y) ∧
      (accepted x y W p t i=true ↔ i%2=0) := by
    obtain ⟨u,v,w⟩ := h.law U A B (i:=i) (by unfold n at hi; omega)
    unfold accepted energy x y
    rw [u,v,w]
    have z := guard (signed i) (by unfold signed; split <;> simp)
    have e : signed i=1 ↔ i%2=0 := by unfold signed; split <;> omega
    exact ⟨z.1,z.2.trans e⟩
  refine ⟨by unfold n; omega,?_,mixCuts _ _,fun i hi => (active i hi).1,?_,
    fun i hi => (h.law U A B (i:=i) (by unfold n at hi; omega)).1⟩
  · rw [show W+n=(T+a)*P+pad-1 by rw [Nat.add_mul]; unfold n; omega]
    exact gapCuts pp (by rw [Nat.add_mul]; omega) pad X U (fun _ => 1)
  have test (i) (hi : i≤n) := (active i hi).2
  have v := Pulses.alternating n _ test
  have z := runCount n (accepted x y W p t)
  have first := test 0 (by omega)
  have last := test n (by omega)
  have even : a*P%2=0 := by rw [Nat.mul_mod,h.even]; simp
  unfold outputs
  unfold n at *
  split at z <;> split at z <;> omega
#print axioms Layout.certify

end BinaryPearson

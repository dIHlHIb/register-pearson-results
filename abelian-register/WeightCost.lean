import WeightDrop
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Fits extend extend_msg Code msg)
open Counting (count)
variable {t D L d N C P : Nat}

theorem glue (x y a b : G) : delta (a+x) (b+y) = delta x y+delta a b := by
  rw [delta,oppSum,shuffle,add_comm (a+ -b)]
  rfl

theorem extendFits {x : Nat → Nat} {u : Nat} (fit : Fits t N x) (ok : u≤N) :
    Fits (t+1) N (extend t u x) := by
  intro i hi; unfold extend; split
  · exact ok
  exact fit i (by omega)

theorem extendCount (x : Nat → Nat) (t u : Nat) :
    count (t+1) (extend t u x)=count t x+u := by
  rw [count,show extend t u x t=u by simp [extend]]
  have s : ∀ i, i<t → extend t u x i=x i :=
    fun i hi => by simp [extend,show i≠t by omega]
  have a := Counting.mono t (extend t u x) x (fun i h => Nat.le_of_eq (s i h))
  have b := Counting.mono t x (extend t u x) (fun i h => Nat.le_of_eq (s i h).symm)
  omega

/-- A one-row price inequality gives a lower bound at every input count.
    P is the cost of one unit of degree and C is the intercept. -/
theorem spend (ax : Axes g h) (hh : h+h=0)
    (price : ∀ i, C≤gapAt N w i+P*i)
    (e : Code G) (t : Nat) (p : Paid g h w L d F) (one : F 0=true) :
    ∃ x y, Fits t N x ∧ Fits t N y ∧ F (delta (msg t e x) (msg t e y))=true ∧
      count t y+t*C+P*d≤count t x+P*L := by
  induction t generalizing d F with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,fun _ _ => by omega,fun _ _ => by omega,?_,?_⟩
    · rwa [delta,opposite]
    simp only [count,Nat.zero_mul,Nat.zero_add]
    exact Nat.mul_le_mul_left P (p.stop one)
  | succ t ih =>
    obtain ⟨i,A,alive,q,a⟩ := extract ax hh p one (e t) N
    obtain ⟨x,y,u,v,s,l⟩ := ih q a
    obtain ⟨c,b,fit,gap,eq⟩ := alive _ s
    refine ⟨extend t c x,extend t b y,extendFits u fit,extendFits v (by omega),?_,?_⟩
    · rwa [extend_msg,extend_msg,glue]
    rw [extendCount,extendCount,Nat.succ_mul]
    rw [Nat.mul_add] at l
    have := price i;omega

theorem annihilate (e : mul g (2^b)=0) (F : V G) : powD g (2^b) F=nilV := by
  have matchD (i : Nat) : powD g i F=traceX (List.replicate i g) F := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [powD,List.replicate_succ,traceX,ih]
      funext x;unfold dr plusV tr diff;rw [add_comm x]
  rw [matchD,twiceTrace,e];funext x;simp [diff,zero_add,nilV]

theorem lower (ax : Axes g h) (hh : h+h=0) (killG : mul g (2^b)=0)
    (price : ∀ i, C≤gapAt N w i+P*i) (ok : Achieves G t N D) :
    t*C≤2*D+P*(2^b-1+w) := by
  classical
  obtain ⟨e,dec,result⟩ := ok
  let A (x : G) := decide (x=0)
  have pos : 0<2^b := by exact Nat.pow_pos (by decide)
  have init : Paid g h w (2^b-1+w) 0 A :=
    ⟨fun _ u => kill (annihilate killG _) (by omega),
     fun _ u => kill (annihilate killG _) (by omega)⟩
  obtain ⟨x,y,u,v,s,l⟩ := spend ax hh price e t init (by simp [A])
  have j : delta (msg t e x) (msg t e y)=0 := of_decide_eq_true s
  rw [delta_eq,zero_add] at j
  have := Register.collision result x y u v j
  rw [Nat.mul_zero] at l
  omega
#print axioms spend
#print axioms lower

end RegisterLimit.Weighted

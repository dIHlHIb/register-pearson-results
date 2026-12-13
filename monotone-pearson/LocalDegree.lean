import PieceSigns
import BlockError
import CorrelationKernel

/-! Degree calculus on the actual integer interval under inspection.
    This does not require a polynomial extension outside the interval. -/
namespace LocalDegree
open PieceSigns BlockError CorrelationKernel

def window (x : Seq) (W i : Nat) : Int := total W (fun j => x (i+j))

def sq (x : Seq) (W i : Nat) : Int := total W (fun j => x (i+j)*x (i+j))

def gate (x : Seq) (W : Nat) (s e p q : Int) (f : Seq) (i : Nat) : Bool :=
  let c := (W:Int)*f i-6*window x W i*s
  let v := (W:Int)*sq x W i-window x W i*window x W i
  decide (0<c) && decide (0<q*q*c*c-36*p*p*v*e)

def Vanishes (l u d : Nat) (f : Seq) : Prop :=
  ∀ i, l≤i → i+d≤u → derivative d f i=0

variable {l u m n : Nat} {f g : Seq}

private theorem lastStep (n : Nat) (f : Seq) (i : Nat) :
    derivative (n+1) f i=derivative n f (i+1)-derivative n f i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (forward f)

theorem Vanishes.raise (hf : Vanishes l u m f) : Vanishes l u (m+1) f := by
  intro i lo hi
  rw [lastStep,hf _ (by omega) (by omega),hf _ lo (by omega)]
  omega

theorem Vanishes.inc (hf : Vanishes l u m f) (h : m≤n) : Vanishes l u n f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.raise

theorem Vanishes.difference (hf : Vanishes l u (m+1) f) (pos : 0<u) :
    Vanishes l (u-1) m (forward f) := by
  intro i lo hi
  exact hf _ lo (by omega)

private theorem translated (n a i : Nat) (f : Seq) :
    derivative n (fun j => f (j+a)) i=derivative n f (i+a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have sh : forward (fun j => f (j+a))=(fun j => forward f (j+a)) := by
      funext j
      simp only [forward]
      rw [show j+1+a=j+a+1 by omega]
    rw [derivative,sh,ih]
    rfl

private theorem derivAdd (n i : Nat) (f g : Seq) :
    derivative n (fun j => f j+g j) i=derivative n f i+derivative n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [lastStep,ih,ih,lastStep,lastStep]; omega

private theorem derivSub (n i : Nat) (f g : Seq) :
    derivative n (fun j => f j-g j) i=derivative n f i-derivative n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [lastStep,ih,ih,lastStep,lastStep]; omega

theorem Vanishes.sub (hf : Vanishes l u m f) (hg : Vanishes l u m g) :
    Vanishes l u m (fun j => f j-g j) := by
  intro i lo hi
  rw [derivSub,hf i lo hi,hg i lo hi]
  omega

theorem Vanishes.product (p : Nat) (hf : Vanishes l u m f) (hg : Vanishes l u n g)
    (size : m+n≤p+1) : Vanishes l u p (fun j => f j*g j) := by
  induction p generalizing f g m n u with
  | zero =>
    intro i lo hi
    change f i*g i=0
    rcases show m=0 ∨ n=0 by omega with rfl|rfl
    · rw [show f i=0 from hf i lo hi,Int.zero_mul]
    · rw [show g i=0 from hg i lo hi,Int.mul_zero]
  | succ p ih =>
    intro i lo hi
    by_cases zero : m=0
    · subst m
      have z : Vanishes l u 0 (fun j => f j*g j) := by
        intro j a b
        change f j*g j=0
        rw [show f j=0 from hf j a b,Int.zero_mul]
      exact z.inc (Nat.zero_le (p+1)) i lo hi
    by_cases zero' : n=0
    · subst n
      have z : Vanishes l u 0 (fun j => f j*g j) := by
        intro j a b
        change f j*g j=0
        rw [show g j=0 from hg j a b,Int.mul_zero]
      exact z.inc (Nat.zero_le (p+1)) i lo hi
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero'
    have sh : Vanishes l (u-1) (m+1) (fun j => f (j+1)) := by
      intro j a b
      rw [translated]
      exact hf _ (by omega) (by omega)
    have rest : Vanishes l (u-1) (n+1) g := fun j a _ => hg j a (by omega)
    have a := ih (hf.difference (by omega)) rest (by omega) i lo (by omega)
    have b := ih sh (hg.difference (by omega)) (by omega) i lo (by omega)
    have rule : forward (fun j => f j*g j)=
        (fun j => forward f j*g j+f (j+1)*forward g j) := by
      funext j
      simp only [forward,Int.sub_mul,Int.mul_sub]
      omega
    rw [derivative,rule,derivAdd,a,b]
    omega

theorem Vanishes.left (hf : Vanishes l u m f) (c : Int) :
    Vanishes l u m (fun j => c*f j) := by
  have con : Vanishes l u 1 (fun _ => c) := by
    intro j _ _
    change c-c=0
    omega
  exact con.product m hf (by omega)

theorem Vanishes.right (hf : Vanishes l u m f) (c : Int) :
    Vanishes l u m (fun j => f j*c) := by
  simpa only [Int.mul_comm c] using hf.left c

private theorem step (x : Seq) (W : Nat) :
    forward (window x W) = (fun i => x (i+W)-x i) := by
  funext i
  induction W with
  | zero => simp [window,forward,total]
  | succ W ih =>
    simp only [forward,window,total,show i+1+W=i+(W+1) by omega] at ih ⊢
    omega

theorem Vanishes.slide (W : Nat) (hx : Vanishes l u m f)
    (hy : Vanishes l u m (fun i => f (i+W))) : Vanishes l u (m+1) (window f W) := by
  intro i lo hi
  rw [derivative,step]
  exact hy.sub hx i lo (by omega)

theorem localSwitch (x : Seq) (W o n : Nat) (s e p q : Int) (f : Seq)
    (cubic : ∀ i, o≤i → i+4≤o+n → derivative 4 f i=0)
    (outgoing : ∀ i, o<i → i≤o+n → d2 x i=0)
    (incoming : ∀ i, o<i → i≤o+n → d2 x (i+W)=0) :
    switches n (fun i => gate x W s e p q f (o+i)) ≤ 9 := by
  have a : Vanishes o (o+n) 2 x := fun i _ hi => outgoing (i+2) (by omega) hi
  have b : Vanishes o (o+n) 2 (fun i => x (i+W)) := by
    intro i lo hi
    rw [translated]
    have hit := incoming (i+2) (by omega) hi
    rw [show i+2+W=i+W+2 by omega] at hit
    exact hit
  have w := a.slide W b
  have h : Vanishes o (o+n) 4 (sq x W) :=
    (a.product 3 a (by decide)).slide W (b.product 3 b (by decide))
  let c := fun i => (W:Int)*f i-6*window x W i*s
  let v := fun i => (W:Int)*sq x W i-window x W i*window x W i
  have fc : Vanishes o (o+n) 4 f := cubic
  have hc : Vanishes o (o+n) 4 c := (fc.left W).sub (((w.left 6).right s).raise)
  have hv : Vanishes o (o+n) 5 v := (h.left W).raise.sub (w.product 5 w (by decide))
  have hg : Vanishes o (o+n) 7 (fun i => q*q*c i*c i-36*p*p*v i*e) :=
    ((hc.left (q*q)).product 7 hc (by decide)).sub
      (((hv.left (36*p*p)).right e).raise.raise)
  exact jointWindow 3 6 o n c (fun i => q*q*c i*c i-36*p*p*v i*e) hc hg

#print axioms Vanishes.product
#print axioms Vanishes.slide
#print axioms localSwitch
end LocalDegree

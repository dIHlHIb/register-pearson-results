import GridIdentity
import GridCurvature
import GridChord

/-! Interpolation acts on the detrended cross term. The trend is
    restored at the exact sample, rather than interpolated. -/
namespace GridInterpolated
open BlockError MarginRows GridIdentity
open Screen (Seq residual trend move size volume scaleOK)
open GridCurvature (cross)

def proxy (bs : List (Nat × Nat)) (k : Nat) (x y : Seq) : Int :=
  residProxy bs (move (residual x) k) (residual y)

def estimate (W S o h i : Nat) (x y : Seq) (a b : Int) : Int :=
  ((h-i:Nat):Int)*a+(i:Int)*b+(S:Int)*h*bias W (o+i) x y

private theorem smooth {x : Seq} {N : Nat} (steps : Steps x N) :
    gentle N (residual x) := by
  intro j hj
  have := steps j hj
  unfold residual trend
  omega

private theorem endpoint (bs : List (Nat × Nat)) (S k N : Nat) (x y : Seq)
    (sc : scaleOK S bs) (fit : k+size bs≤N)
    (hx : Steps x N) (hy : Steps y (size bs)) :
    12*(((S:Int)*cross (size bs) (residual x) (residual y) k-proxy bs k x y).natAbs:Int)≤
      (S:Int)*volume bs := by
  have gx : gentle (size bs) (move (residual x) k) := by
    intro j hj
    unfold move
    rw [←Nat.add_assoc]
    exact smooth hx (k+j) (by omega)
  have b := residualError bs S _ _ sc gx (smooth hy)
  unfold cross proxy move
  dsimp only at b
  unfold move at b
  omega

private theorem price (h S L E D : Nat) (V : Int) (vol : 12*(E:Int)≤(S:Int)*V)
    (bound : D≤h*E+S*h*(2*L)*(h*h-1)/6) :
    12*(D:Int) ≤ (S:Int)*h*(V+4*L*((h*h-1:Nat):Int)) := by
  have first := Int.mul_le_mul_of_nonneg_left vol (Int.ofNat_nonneg h)
  have term : S*h*(2*L)*(h*h-1)=2*(S*h*L*(h*h-1)) := by ac_rfl
  rw [term] at bound
  have both : 12*D≤12*(h*E)+4*(S*h*L*(h*h-1)) := by omega
  have bi := Int.ofNat_le.mpr both
  simp only [Int.natCast_mul,Int.natCast_add,show ((12:Nat):Int)=12 by rfl,
    show ((4:Nat):Int)=4 by rfl] at bi
  rw [Int.mul_add]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at first bi ⊢
  omega

/-- End-to-end error certificate for an arbitrary shared-scale partition.
    The signal can start at any value. Only the template is anchored. -/
theorem certified (bs : List (Nat × Nat)) (S o h i N : Nat) (x y : Seq)
    (sc : scaleOK S bs) (wp : 0<size bs) (hp : 0<h) (inside : i≤h)
    (fit : o+h+size bs≤N) (hx : Steps x N) (hy : Steps y (size bs)) (origin : y 0=0) :
    let W := size bs
    let a := proxy bs o x y
    let b := proxy bs (o+h) x y
    let gap := (S:Int)*h*total W (fun j => x (o+i+j)*y j)-estimate W S o h i x y a b
    12*(gap.natAbs:Int) ≤ (S:Int)*h*(volume bs+4*((W-1:Nat):Int)*((h*h-1:Nat):Int)) := by
  intro W a b gap
  let f := cross W (residual x) (residual y)
  have curv (j : Nat) (top : j+2≤h) :
      (f (o+j+2)-2*f (o+j+1)+f (o+j)).natAbs ≤ 2*(W-1) := by
    apply GridCurvature.curvature wp _ (smooth hy) (by simp [Screen.residual,trend,origin])
    exact fun t ht => smooth hx t (by omega)
  let E := max ((S:Int)*f o-a).natAbs ((S:Int)*f (o+h)-b).natAbs
  have vol : 12*(E:Int)≤(S:Int)*volume bs := by
    have left := endpoint bs S o N x y sc (by omega) hx hy
    have right := endpoint bs S (o+h) N x y sc fit hx hy
    unfold E
    rw [Nat.max_def]
    split
    · exact right
    · exact left
  have result := GridChord.approx f o h i (2*(W-1)) S E a b hp inside curv
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have eq : gap=(h:Int)*(S:Int)*f (o+i)-(((h-i:Nat):Int)*a+(i:Int)*b) := by
    unfold gap estimate f cross
    rw [splitDot,Int.mul_add,Int.mul_comm (S:Int) (h:Int)]
    omega
  rw [eq]
  exact price h S (W-1) E _ _ vol result

def node (h B k : Nat) (x y : Seq) : Int :=
  CorrelationKernel.conv (chunks h (residual x))
    (rev B (chunks h (residual y))) (B-1+k)

theorem proxyNode (h B k : Nat) (x y : Seq) (bp : 0<B) :
    proxy (regular h B) (k*h) x y=node h B k x y := by
  have eq := GridIdentity.uniformGrid h B k x y bp
  unfold GridIdentity.approx readout at eq
  rw [(regularData h B).1] at eq
  exact Int.add_left_cancel eq

theorem uniform (h B k i N : Nat) (x y : Seq) (bp : 0<B) (hp : 0<h)
    (inside : i≤h) (fit : k*h+h+B*h≤N)
    (hx : Steps x N) (hy : Steps y (B*h)) (origin : y 0=0) :
    let gap := (h:Int)*h*total (B*h) (fun j => x (k*h+i+j)*y j)-
                  estimate (B*h) h (k*h) h i x y (node h B k x y) (node h B (k+1) x y)
    12*(gap.natAbs:Int) ≤ (h:Int)*h*((B:Int)*weight h+4*((B*h-1:Nat):Int)*((h*h-1:Nat):Int)) := by
  obtain ⟨len,vol,sc⟩ := regularData h B
  have b := certified _ h (k*h) h i N x y sc (by rw [len]; exact Nat.mul_pos bp hp)
    hp inside (by rwa [len]) hx (by rwa [len]) origin
  dsimp only at b
  rw [len,vol,proxyNode _ _ _ _ _ bp,show k*h+h=(k+1)*h by rw [Nat.succ_mul],
    proxyNode _ _ _ _ _ bp] at b
  exact b

#print axioms certified
#print axioms proxyNode
#print axioms uniform
end GridInterpolated

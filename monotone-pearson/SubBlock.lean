import BlockCenter
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


variable {l r u v : Nat} {s : Nat → Bool} {B : Int}

theorem growMargin {h : Bool} (m : Margin G p q V a h) (pos : 0<c) :
    Margin G p q (c*c*V) (c*a) h := by
  have scale (b : Int) (k : Int) :
      c*c*(G*q*(6*b)*(G*q*(6*b)))=G*q*(6*(c*b))*(G*q*(6*(c*b))) ∧
      c*c*(36*k*k*V)=36*k*k*(c*c*V) := by constructor <;> ac_rfl
  have mp := Int.le_of_lt (Int.mul_pos pos pos)
  unfold Margin at *
  split at m
  · rename_i e
    rw [if_pos e]
    refine ⟨Int.mul_pos pos m.1,?_⟩
    have := scale a (G*p+q)
    rw [←this.1,←this.2]
    exact Int.mul_le_mul_of_nonneg_left m.2 mp
  rename_i e
  rw [if_neg e]
  rcases m with m|⟨z,t⟩
  · have := Int.mul_le_mul_of_nonneg_left m (Int.le_of_lt pos)
    rw [Int.mul_zero] at this
    exact .inl this
  right
  have := scale a (G*p-q)
  rw [←this.1,←this.2]
  exact ⟨z,Int.mul_le_mul_of_nonneg_left t mp⟩

structure Profile (W n : Nat) (x y : Seq) (s : Nat → Bool) (G p q B : Int) : Prop where
  width : 0<W
  gp : 0<G
  pp : 0≤p
  qp : 0<q
  pq : p≤q
  yp : 0<cov W y y
  non : 0≤B
  smooth : tv W y*tv W y≤B*((W:Int)*cov W y y)
  gap : ∀ i, i≤n → Margin G p q (energy x y W i) (prodAt W x y i) (s i)

def rate (B G : Int) := 80*(6*G+B*(G*G))

def spanCost (s : Nat → Bool) (l r : Nat) := (switches r s:Int)-switches l s

theorem offset (s : Nat → Bool) (l n : Nat) :
    switches (l+n) s=switches l s+switches n (fun j => s (l+j)) := by
  induction n with
  | zero => simp [switches]
  | succ n ih =>
    rw [Nat.add_succ,switches,ih,switches]
    simp only [Nat.add_assoc]

theorem Profile.localCost (h : Profile W n x y s G p q B) (short : r-l+(r-l)≤W)
    (endp : r≤n) (lp : 0<L) (lo : varAt W x l≤4*L) (hi : varAt W x r≤4*L)
    (left : l≤u) (right : v≤r) (uv : u≤v)
    (low : ∀ i, u≤i → i≤v → L≤varAt W x i) : spanCost s u v≤rate B G := by
  let w := (W:Int)
  let a := total W (shift x l)
  let z := affine w a (shift x l)
  let t := shift z (u-l)
  have wp : 0<w := by have := h.width; unfold w; omega
  have w2 := Int.mul_pos wp wp
  have c : total (r-l+W) (sq z)≤80*(w*L) := by
    apply centerBudget _ short
    · simpa only [varAt,translate,Nat.add_zero] using lo
    simpa only [varAt,translate,Nat.add_sub_of_le (show l≤r by omega)] using hi
  have cap : w*total (v-u+W) (sq t)≤80*(w*w*L) := by
    have f := portion (W:=r-l+W) (n:=v-u+W) (i:=u-l) z (by omega)
    have j := Int.mul_le_mul_of_nonneg_left (Int.le_trans f c) (Int.le_of_lt wp)
    rw [show w*(80*(w*L))=80*(w*w*L) by ac_rfl] at j
    exact j
  have form (i) : shift t i=affine w a (shift x (u+i)) := by
    funext j
    change w*x (l+(u-l+(i+j)))-a=w*x (u+i+j)-a
    rw [show l+(u-l+(i+j))=u+i+j by omega]
  have m (i) (fit : i≤v-u) : w*w*L≤varAt W t i := by
    rw [varAt,form,covBoth]
    exact Int.mul_le_mul_of_nonneg_left (low (u+i) (by omega) (by omega)) (Int.le_of_lt w2)
  have g (i) (fit : i≤v-u) :
      Margin G p q (energy t y W i) (prodAt W t y i) (s (u+i)) := by
    rw [energy,prodAt,form,covBoth,covL,Int.mul_assoc (w*w)]
    exact growMargin (h.gap _ (by omega)) wp
  have z1 := switchesBound (s:=fun i => s (u+i)) h.gp h.pp h.qp h.pq (by omega : v-u≤W)
    (Int.mul_pos w2 lp) h.yp m g cap h.non h.smooth
  have eq := offset s u (v-u)
  rw [Nat.add_sub_of_le uv] at eq
  unfold spanCost rate
  omega

#print axioms Profile.localCost

end PatternBound

import IntervalWrap
namespace IntervalRows
open Counting
variable {n t D M s g h m k : Nat}

theorem clipped (g c : Nat) (hp : 0<g) : Filled n (fun x => min (x/g) c) := by
  unfold Filled
  dsimp only
  refine ⟨by simp,?_,?_⟩
  · intro x hx
    have : x/g≤n/g := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) hx)
    omega
  intro j hj
  have room : j*g≤n := (Nat.le_div_iff_mul_le hp).mp (by omega)
  exact ⟨_,room,by rw [Nat.mul_div_cancel _ hp,Nat.min_eq_left (by omega)]⟩

theorem upper (hs : 2≤s) (rect : n+1=g*s) (hp : 0<h) (up : h≤g)
    (ceil : n+1≤h*(s+1)) (space : s*t+1≤M+k) (hk : k≤t)
    (price : (h-1)*t+s*(g-h)*k≤2*D) : Possible t n D M := by
  let a := t-k
  have len : a+k=t := Nat.sub_add_cancel hk
  let c := fun i => if i<a then s else s-1
  let e := fun i => if i<a then h-1 else h-1+s*(g-h)
  have cap : count t c=a*s+k*(s-1) := len ▸ Slope.blockCount a k _ _
  have bill : count t e=a*(h-1)+k*(h-1+s*(g-h)) := len ▸ Slope.blockCount a k _ _
  have cash : s*(g-h)+h*s=n+1 := by
    rw [Nat.mul_comm s,Nat.sub_mul,rect]
    have := Nat.mul_le_mul_right s up
    omega
  have budget : count t e≤2*D := by
    rw [bill,Nat.mul_add,←Nat.add_assoc,←Nat.add_mul,len,Nat.mul_comm k, Nat.mul_comm t]
    exact price
  have enough : count t c<M := by
    have := Nat.mul_le_mul_left k (show 1≤s by omega)
    rw [Nat.mul_one] at this
    rw [cap,Nat.mul_sub,Nat.mul_one]
    have eq := congrArg (fun x => x*s) len
    dsimp only at eq
    rw [Nat.add_mul,Nat.mul_comm t] at eq
    omega
  refine ⟨by omega,_,_,fun i _ => clipped h (c i) hp,
    ChipFrontier.clippedProtocol t n h D M c e hp ?_ budget enough⟩
  intro i _
  rw [Nat.mul_succ] at ceil
  have hs' := Nat.mul_le_mul_left h (show 1≤s by omega)
  rw [Nat.mul_one] at hs'
  by_cases early : i<a
  · simp only [c,e,if_pos early]; omega
  · simp only [c,e,if_neg early]
    rw [Nat.mul_sub h s,Nat.mul_one]
    omega

/-- Exact optimum for arbitrary scalar tables filling the interval between
    endpoint codes. Reduction modulo M and arbitrary decoders are allowed. -/
theorem frontier (bias : (g-1)*t≤n*(t/2)) (hs : 2≤s) (hg : s+1≤g) (rect : n+1=g*s)
    (ceil : (h-1)*(s+1)≤n ∧ n+1≤h*(s+1)) (hp : 0<h) (up : h≤g)
    (space : M+k=s*t+1) (hk : k≤t) :
    Possible t n D M ↔
      min ((g-1)*t) ((h-1)*t+s*(g-h)*k)≤2*D := by
  refine ⟨fun ok => converse ok bias hs hg rect ceil hp up (by omega),?_⟩
  intro loss
  by_cases flat : (g-1)*t≤2*D
  · apply upper (k:=t) hs rect (show 0<g by omega) (Nat.le_refl _) _ (by omega)
      (Nat.le_refl _) (by simpa)
    rw [rect,Nat.mul_succ]; omega
  exact upper hs rect hp up ceil.2 (by omega) hk (by omega)

theorem byte (large : 2≤t) (space : M+k=8*t+1) (hk : k≤t) :
    Possible t 255 D M ↔ min (31*t) (28*t+24*k)≤2*D := by
  exact frontier (s:=8) (g:=32) (h:=29) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) space hk

theorem gap : Possible 256 255 3967 M ↔ 2018≤M := by
  constructor
  · intro model
    by_cases le : M≤2017
    · have := converse (s:=8) (t:=256) (g:=32) (h:=29) (k:=32) model (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      omega
    omega
  · intro le
    exact upper (s:=8) (g:=32) (h:=29) (k:=31) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by decide) (by decide)

theorem physical (possible : Possible t n D M) : Register.Feasible t n D M := by
  obtain ⟨pos,enc,dec,_,w⟩ := possible
  exact Register.implements ⟨pos,enc,dec,w⟩

#print axioms upper
#print axioms frontier
#print axioms byte
#print axioms gap
#print axioms physical
end IntervalRows

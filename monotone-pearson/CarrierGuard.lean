import CarrierLaw
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}

namespace Data
variable (d : Data) {G p q u e f y₀ x₀ B₀ C E V : Int}

def down (j : Nat) := total d.carrier (fun l => -d.peak j l*d.ripple l)
def evenGain (j : Nat) := total d.carrier (fun l => (d.peak j l-d.earlier j l)*d.ripple l)
def lateGain (j : Nat) := total d.carrier (fun l => d.recent j l*d.ripple l)
def valley (t : Nat) : Bool := decide (t<d.phases ∧ t%2=1)
def normY := cov d.width d.template d.template

theorem maskCases (j t : Nat) (even : 0≤d.evenGain j) (late : 0≤d.lateGain j) :
    (d.valley t=true → d.steps t=0 ∧ d.extra j t=d.down j) ∧
    (d.valley t=false → 0≤d.extra j t) := by
  by_cases early : t<d.phases
  · by_cases odd : t%2=1
    · have : d.valley t=true := by simp [valley,early,odd]
      rw [this]
      simp [steps,show t+1-d.phases=0 by omega,extra,down,spin,early,odd]
    have : d.valley t=false := by simp [valley,early,odd]
    rw [this]
    simpa [extra,evenGain,spin,early,show t%2=0 by omega] using even
  have : d.valley t=false := by simp [valley,early]
  rw [this]
  refine ⟨by simp,fun _ => ?_⟩
  unfold extra
  simp only [spin,if_neg early,Int.mul_assoc]
  let b := ((min (t+1-d.phases) d.phases%2:Nat):Int)
  have eq : total d.carrier (fun l => b*(d.recent j l*d.ripple l))=d.lateGain j*b := by
    unfold lateGain
    rw [←factor]
    exact congrSum _ _ _ (fun i _ => Int.mul_comm _ _)
  rw [eq]
  exact Int.mul_nonneg late (by unfold b; omega)

theorem bounds {t n c s b : Int} (tn : 0≤t) (fit : t≤n)
    (cp : 0<c) (lower : n*(b*b)≤s) :
    c≤c+t*s-t*b*(t*b) ∧ 0<c+t*s-t*b*(t*b) ∧ c+t*s-t*b*(t*b)≤c+t*s := by
  have := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right fit (RampEnergy.sqn b)) lower) tn
  rw [show t*(t*(b*b))=t*b*(t*b) by ac_rfl] at this
  have := RampEnergy.sqn (t*b)
  omega

theorem rise {a b m n r i s x y : Int}
    (hi : 0≤i) (nx : 0≤x) (ny : 0≤y)
    (cap : r≤a+i*b) (start : 0<m) (gain : 0≤n) (bonus : m+i*n≤s)
    (first : x*a≤y*(m*m)) (grow : x*b≤y*(2*(m*n))) :
    0<s ∧ x*r≤y*(s*s) := by
  have := Int.mul_nonneg hi gain
  refine ⟨by omega,?_⟩
  have sq : m*m+i*(2*(m*n))≤s*s := by
    have := RampEnergy.sqn (i*n)
    apply Int.le_trans _ (Int.mul_le_mul bonus bonus (by omega) (by omega))
    rw [Int.add_mul,Int.mul_add,Int.mul_add,show m*(i*n)=i*(m*n) by ac_rfl,
      show i*n*m=i*(m*n) by ac_rfl,show i*(2*(m*n))=2*(i*(m*n)) by ac_rfl]
    omega
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left cap nx)
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left sq ny)
  rw [Int.mul_add,Int.mul_add y,Int.mul_left_comm x i,Int.mul_left_comm y i]
  exact Int.add_le_add first (Int.mul_le_mul_of_nonneg_left grow hi)

def baseC (j : Nat) := 6*((d.width:Int)*d.base0 j)
def gainC (j : Nat) := 6*((d.width:Int)*d.gain j)
def dipC (j : Nat) := 6*((d.width:Int)*(d.base0 j+d.down j))

structure Guard (G p q : Int) (j : Nat) : Prop where
  even : 0≤d.evenGain j
  late : 0≤d.lateGain j
  level : 0<d.level j
  slope : ((d.period-d.phases:Nat):Int)*(d.delta j*d.delta j)≤d.slope j
  pos : 0<d.baseC j
  gain : 0≤d.gainC j
  start : 36*(G*p+q)*(G*p+q)*d.normY*d.level j≤G*q*(G*q)*(d.baseC j*d.baseC j)
  tangent : 36*(G*p+q)*(G*p+q)*d.normY*d.slope j≤G*q*(G*q)*(2*(d.baseC j*d.gainC j))
  fall : d.dipC j≤0 ∨ (G*q*d.dipC j)*(G*q*d.dipC j)≤36*(G*p-q)*(G*p-q)*(d.level j*d.normY)

theorem check (h : d.Fits) (hj : j<d.rounds) (ht : t<d.period)
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (side : q≤G*p) (g : d.Guard G p q j) :
    let i := j*d.period+t
    let v := cov d.width (shift d.text i) (shift d.text i)
    let V := energy d.text d.template d.width i
    let C := 6*cov d.width (shift d.text i) d.template
    d.level j≤v ∧ v≤d.level j+d.steps t*d.slope j ∧
      MarginGap.Gap G p q V C ∧ MarginGap.test p q V C=(!d.valley t) := by
  intro i v V C
  have e : v=d.level j+d.steps t*d.slope j-(d.steps t*d.delta j)*(d.steps t*d.delta j) :=
    d.spread h hj ht
  have vi : V=v*d.normY := rfl
  have c : C=6*((d.width:Int)*(d.base0 j+d.steps t*d.gain j+d.extra j t)) := by
    unfold C i
    rw [d.joint h hj ht]
  have st : 0≤d.steps t := by unfold steps; omega
  have b := bounds st (by unfold steps; omega : d.steps t≤((d.period-d.phases:Nat):Int)) g.level g.slope
  rw [←e] at b
  have yn : 0<d.normY := h.positive
  have vp : 0<V := Int.mul_pos b.2.1 yn
  have tiny : (G*(C-C))*(G*(C-C))<36*V := by rw [Int.sub_self,Int.mul_zero,Int.zero_mul]; omega
  refine ⟨b.1,b.2.2,?_⟩
  have mask := d.maskCases j t g.even g.late
  cases val : d.valley t with
  | true =>
    obtain ⟨zero,dip⟩ := mask.1 val
    have vc : V=d.level j*d.normY := by rw [vi,e,zero]; simp
    have cc : C=d.dipC j := by rw [c,dipC,zero,dip,Int.zero_mul,Int.add_zero]
    have lower := g.fall
    rw [←cc,←vc] at lower
    exact ⟨.inr ⟨side,lower⟩, MarginGap.sureMiss gp qp vp side lower _ tiny⟩
  | false =>
    have extra := Int.mul_nonneg (show 0≤(d.width:Int) by omega) (mask.2 val)
    have strong : d.baseC j+d.steps t*d.gainC j≤C := by
      rw [c,baseC,gainC,Int.mul_add (d.width:Int),Int.mul_add (d.width:Int),Int.mul_add 6,
        Int.mul_add 6,show 6*((d.width:Int)*(d.steps t*d.gain j))=d.steps t*(6*((d.width:Int)*d.gain j)) by ac_rfl]
      omega
    have xp : 0≤36*(G*p+q)*(G*p+q)*d.normY := by
      rw [Int.mul_assoc 36]
      exact Int.mul_nonneg (Int.mul_nonneg (by decide) (RampEnergy.sqn _)) (Int.le_of_lt yn)
    obtain ⟨pos,claim⟩ := rise st xp (RampEnergy.sqn (G*q)) b.2.2 g.pos g.gain strong g.start g.tangent
    have high : 36*(G*p+q)*(G*p+q)*V≤(G*q*C)*(G*q*C) := by
      rw [vi]
      rw [show 36*(G*p+q)*(G*p+q)*(v*d.normY)=36*(G*p+q)*(G*p+q)*d.normY*v by ac_rfl,
        show G*q*C*(G*q*C)=G*q*(G*q)*(C*C) by ac_rfl]
      exact claim
    exact ⟨.inl ⟨pos,high⟩, MarginGap.sureHit gp qp vp pp pos high _ tiny⟩

#print axioms check
end Data
end Carrier

import DyadicRoutes

/-! Array layout for the dyadic correction. Each product is an ordinary
    (non-cyclic) convolution. Fold by the number of slots and query a
    second target for the possible carry when truncation is used. -/
namespace DyadicProducts
open BucketMoment (Event Stream conv moment pref)
open DyadicRoutes
open DyadicNoise

def pairSum (xs ys : List Event) (F : Event → Event → Int) :=
  (xs.map (fun x => (ys.map (F x)).sum)).sum

private theorem mapAdd (l : List Event) (f g : Event → Int) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem mapMul (l : List Event) (a : Int) (f : Event → Int) :
    (l.map (fun x => a*f x)).sum=a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem add (xs ys : List Event) (F G : Event → Event → Int) :
    pairSum xs ys (fun x y => F x y+G x y)=pairSum xs ys F+pairSum xs ys G := by
  unfold pairSum
  simp only [mapAdd]

private theorem sub (xs ys : List Event) (F G : Event → Event → Int) :
    pairSum xs ys (fun x y => F x y-G x y)=pairSum xs ys F-pairSum xs ys G := by
  have h := add xs ys (fun x y => F x y-G x y) G
  rw [show (fun x y => F x y-G x y+G x y)=F by funext x y; omega] at h
  omega

private theorem mul (xs ys : List Event) (a : Int) (F : Event → Event → Int) :
    pairSum xs ys (fun x y => a*F x y)=a*pairSum xs ys F := by
  unfold pairSum
  simp only [mapMul]

private theorem same (xs ys : List Event) (F G : Event → Event → Int)
    (eq : ∀ x y, F x y=G x y) : pairSum xs ys F=pairSum xs ys G := by
  rw [show F=G from funext (fun x => funext (eq x))]

private theorem zero (xs ys : List Event) : pairSum xs ys (fun _ _ => 0)=0 := by
  have a (l : List Event) : (l.map (fun _ => (0:Int))).sum=0 := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  simp only [pairSum,a]

def hist (place : Event → Nat) (f : Event → Int) (xs : List Event) (d : Nat) :=
  (xs.map (fun x => if place x=d then f x else 0)).sum

private theorem before (xs ys : List Event) (place : Event → Nat) (f g : Event → Int) (d : Nat) :
    pref (conv (hist place f xs) (hist place g ys)) d=
      pairSum xs ys (fun x y => if place x+place y<d then f x*g y else 0) := by
  have eq (l : List Event) (v : Event → Int) :
      hist place v l=moment 1 0 (l.map (fun x => (place x,v x))) := by
    funext i
    simp only [hist,moment,List.map_map,Function.comp_def,Nat.div_one,Int.pow_zero,Int.mul_one]
  rw [eq,eq]
  have h := BucketMoment.monomial 1 d (xs.map (fun x => (place x,f x)))
    (ys.map (fun y => (place y,g y))) 0 0
  simpa only [pairSum,BucketMoment.channel,BucketMoment.terms,
    List.map_map,Function.comp_def,Nat.div_one,Int.pow_zero,Int.mul_one] using h.symm

theorem coefficient (xs ys : List Event) (place : Event → Nat) (f g : Event → Int) (d : Nat) :
    conv (hist place f xs) (hist place g ys) d=
      pairSum xs ys (fun x y => if place x+place y=d then f x*g y else 0) := by
  have all := before xs ys place f g (d+1)
  rw [pref,before] at all
  have piece : pairSum xs ys (fun x y => if place x+place y<d+1 then f x*g y else 0)=
      pairSum xs ys (fun x y => if place x+place y<d then f x*g y else 0)+
      pairSum xs ys (fun x y => if place x+place y=d then f x*g y else 0) := by
    rw [←add]
    apply same
    intro x y
    split <;> split <;> split <;> omega
  omega

def fold (M : Nat) (v : Stream) (j : Nat) := v j+v (j+M)
def prev (M j : Nat) := if j=0 then M-1 else j-1

private theorem foldRule (M z j : Nat) (a : Int) (size : z<2*M) (small : j<M) :
    (if z=j then a else 0)+(if z=j+M then a else 0)=(if z%M=j then a else 0) := by
  by_cases lo : z<M
  · rw [Nat.mod_eq_of_lt lo,if_neg (show ¬z=j+M by omega),Int.add_zero]
  · rw [Nat.mod_eq_sub_mod (by omega : M≤z),Nat.mod_eq_of_lt (by omega : z-M<M)]
    split <;> split <;> split <;> omega

private theorem prevRule (M z j : Nat) (mp : 2≤M) (small : j<M) :
    z%M=prev M j ↔ (z+1)%M=j := by
  have e := Nat.mod_add_mod_eq (a:=z) (b:=1) (c:=M)
  rw [Nat.mod_eq_of_lt (by omega : 1<M)] at e
  have := Nat.mod_lt z (by omega : 0<M)
  unfold prev
  split at e <;> split <;> omega

theorem folded (xs ys : List Event) (place : Event → Nat) (f g : Event → Int)
    (M j : Nat) (stock : ∀ e, place e<M) (small : j<M) :
    fold M (conv (hist place f xs) (hist place g ys)) j=
      pairSum xs ys (fun x y => if (place x+place y)%M=j then f x*g y else 0) := by
  rw [fold,coefficient,coefficient,←add]
  apply same
  intro x y
  exact foldRule M _ _ _ (by have := stock x; have := stock y; omega) small

def index (h a D M : Nat) (x : Event) := DyadicHash.H a D M (x.1/(2*h))

def read (a D M t : Nat) (v : Stream) :=
  let j := DyadicHash.H a D M t
  fold M v j + if D=1 then 0 else fold M v (prev M j)

theorem readExact (xs ys : List Event) (h a D M t : Nat) (f g : Event → Int) (mp : 2≤M) :
    read a D M t (conv (hist (index h a D M) f xs) (hist (index h a D M) g ys)) =
      pairSum xs ys (fun x y => if hashed a D M (x.1/(2*h)) (y.1/(2*h)) t then f x*g y else 0) := by
  let j := DyadicHash.H a D M t
  let place := index h a D M
  have stock (x : Event) : place x<M := Nat.mod_lt _ (by omega)
  have small : j<M := Nat.mod_lt _ (by omega)
  have prior : prev M j<M := by unfold prev; split <;> omega
  unfold read
  dsimp only
  rw [folded _ _ _ _ _ _ _ stock small]
  by_cases one : D=1
  · rw [if_pos one,Int.add_zero]
    apply same
    intro x y
    simp only [place,j,index,hashed,one,ne_eq,not_true_eq_false,false_and,or_false,decide_eq_true_eq]
  rw [if_neg one,folded _ _ _ _ _ _ _ stock prior,←add]
  apply same
  intro x y
  simp only [prevRule M (place x+place y) j mp small]
  have dis := DyadicHash.disjoint (place x+place y) mp
  unfold place index at dis
  simp only [place,j,index,hashed,one,ne_eq,not_false_eq_true,true_and,decide_eq_true_eq]
  split <;> split <;> split <;> omega

def column (h a D M b : Nat) (xs : List Event) (f : Event → Int) :=
  hist (index h a D M) (fun x => if x.1/h%2=b then f x else 0) xs

def product (h k a D M : Nat) (xs ys : List Event) (q : Route) (f g : Event → Int) :=
  if q.1≤k/(2*h) then
    read a D M (k/(2*h)-q.1)
      (conv (column h a D M q.2.1 xs f) (column h a D M q.2.2 ys g))
  else 0

theorem productPairs (h k a D M : Nat) (xs ys : List Event) (q : Route)
    (f g : Event → Int) (mp : 2≤M) :
    product h k a D M xs ys q f g=pairSum xs ys (fun x y =>
      if probe h k (hashed a D M) q x.1 y.1 then f x*g y else 0) := by
  unfold product column
  by_cases ok : q.1≤k/(2*h)
  · rw [if_pos ok,readExact _ _ _ _ _ _ _ _ _ mp]
    apply same
    intro x y
    by_cases right : x.1/h%2=q.2.1 <;> by_cases left : y.1/h%2=q.2.2 <;>
      simp [probe,ok,right,left]
  · rw [if_neg ok]
    simp only [probe,ok,false_and,decide_false,Bool.false_and,Bool.false_eq_true,if_false,zero]

private theorem castSum (l : List Event) (f : Event → Nat) :
    ((l.map f).sum:Int)=(l.map (fun x => (f x:Int))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

/-- The four parity choices use four products of absolute weights.
    The two parent targets read different positions of those same arrays. -/
def absolute (h k a D M : Nat) (xs ys : List Event) (q : Route) :=
  (product h k a D M xs ys q (fun e => e.2.natAbs) (fun e => e.2.natAbs)).toNat

theorem massProduct (h k a D M : Nat) (xs ys : List Event) (q : Route) (mp : 2≤M) :
    absolute h k a D M xs ys q=mass xs ys (probe h k (hashed a D M) q) := by
  have eq : product h k a D M xs ys q (fun e => e.2.natAbs) (fun e => e.2.natAbs)=
      (mass xs ys (probe h k (hashed a D M) q):Int) := by
    rw [productPairs _ _ _ _ _ _ _ _ _ _ mp]
    unfold pairSum mass
    simp only [castSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    split <;> simp only [Int.natAbs_mul,Int.natCast_mul,Int.natCast_zero]
  rw [absolute,eq]
  rfl

def power (h p : Nat) (x : Event) : Int :=
  x.2*((x.1%h:Nat):Int)^p

def mixed (h k a D M : Nat) (xs ys : List Event) (q : Route) (p r : Nat) :=
  product h k a D M xs ys q (power h p) (power h r)

private theorem mixedEq (h k a D M : Nat) (xs ys : List Event) (q : Route)
    (p r : Nat) (mp : 2≤M) :
    mixed h k a D M xs ys q p r=pairSum xs ys (fun x y =>
      (if probe h k (hashed a D M) q x.1 y.1 then x.2*y.2 else 0)*
        (((x.1%h:Nat):Int)^p*((y.1%h:Nat):Int)^r)) := by
  rw [mixed,productPairs _ _ _ _ _ _ _ _ _ _ mp]
  apply same
  intro x y
  unfold power
  split
  · ac_rfl
  · rw [Int.zero_mul]

/-- Each of the two equal-parity masks consumes the same ten
    signed moment products for every t and every point in that cell. -/
def localValue (h k a D M : Nat) (xs ys : List Event) (q : Route) :=
  let c := mixed h k a D M xs ys q
  BucketMoment.evaluate (k%(2*h):Nat)
    (c 0 0) (c 1 0+c 0 1) (c 2 0+2*c 1 1+c 0 2)
    (c 3 0+3*c 2 1+3*c 1 2+c 0 3)

private theorem regroup (r v x y : Int) :
    BucketMoment.evaluate r
      (v*(x^0*y^0))
      (v*(x^1*y^0)+v*(x^0*y^1))
      (v*(x^2*y^0)+2*(v*(x^1*y^1))+v*(x^0*y^2))
      (v*(x^3*y^0)+3*(v*(x^2*y^1))+3*(v*(x^1*y^2))+v*(x^0*y^3))
    = v*BucketTail.poly (r-x-y) := by
  have eq : BucketTail.poly (r-x-y)=BucketMoment.cubic (r-x-y) := by
    simp only [BucketTail.poly,BucketMoment.cubic,Int.pow_succ,Int.pow_zero,Int.one_mul]
  rw [eq,BucketMoment.expand]
  unfold BucketMoment.evaluate
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem correctionProduct (h k a D M : Nat) (xs ys : List Event) (q : Route) (mp : 2≤M) :
    localValue h k a D M xs ys q=estimate h k xs ys (probe h k (hashed a D M) q) := by
  let m := probe h k (hashed a D M) q
  have row : estimate h k xs ys m=pairSum xs ys (fun x y =>
      (if m x.1 y.1 then x.2*y.2 else 0)*kernel h k x.1 y.1) := by
    unfold estimate BucketTail.weighted pairSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    dsimp only
    split <;> simp
  rw [row]
  unfold localValue
  simp only [BucketMoment.evaluate,mixedEq h k a D M xs ys q _ _ mp,←mul,←add,←sub]
  apply same
  intro x y
  exact regroup _ _ _ _

def totalMass (h k a D M : Nat) (xs ys : List Event) (s : Route → Bool) :=
  (routes.map (fun q => if s q then absolute h k a D M xs ys q else 0)).sum

def shifted (k z s a b c d : Int) :=
  BucketMoment.evaluate k
    (s*a)
    (s*z*a+s*b)
    (s*z*z*a+2*(s*z*b)+s*c)
    (s*z*z*z*a+3*(s*z*z*b)+3*(s*z*c)+s*d)

/-- Merge a signed origin event with the local moments. Restoring
    the origin commutes with evaluation of the cubic. -/
theorem translate (k z s a b c d : Int) :
    shifted k z s a b c d=s*BucketMoment.evaluate (k-z) a b c d := by
  unfold shifted BucketMoment.evaluate
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one,
    Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

def global (h k a D M : Nat) (xs ys : List Event) :=
  let c := mixed h k a D M xs ys (corr h k)
  let z := k/(2*h)*(2*h)
  let sign : Int := 2*((k/h%2:Nat):Int)-1
  shifted k z sign (c 0 0) (c 1 0+c 0 1)
    (c 2 0+2*c 1 1+c 0 2) (c 3 0+3*c 2 1+3*c 1 2+c 0 3)

theorem globalEq (h k a D M : Nat) (xs ys : List Event) (mp : 2≤M) :
    global h k a D M xs ys=
    orient h k (estimate h k xs ys (probe h k (hashed a D M) (corr h k))) := by
  have eq : (k:Int)-((k/(2*h)*(2*h):Nat):Int)=((k%(2*h):Nat):Int) := by
    have := Nat.div_add_mod k (2*h)
    rw [Nat.mul_comm] at this
    omega
  rw [←correctionProduct _ _ _ _ _ _ _ _ mp]
  unfold global
  dsimp only
  rw [translate,eq]
  change (2*((k/h%2:Nat):Int)-1)*localValue h k a D M xs ys (corr h k)=_
  unfold orient
  by_cases right : k/h%2=0
  · rw [if_pos right,show 2*((k/h%2:Nat):Int)-1= -1 by omega,Int.neg_mul,Int.one_mul]
  · rw [if_neg right,show 2*((k/h%2:Nat):Int)-1=1 by omega,Int.one_mul]

/-- Four absolute products cover the four parity pairs. The signed
    correction uses just the two equal-parity choices with ten
    products per choice. All queries share these 24 arrays. -/
theorem lookup24 (h k a D M : Nat) (xs ys : List Event) (hp : 0<h) (dp : 0<D) (mp : 2≤M)
    (lb : Nat) (low : lb≤BucketTail.mass (2*h) k xs ys) :
    let total := totalMass h k a D M xs ys DyadicRoutes.all
    let slack := total-lb
    let c := totalMass h k a D M xs ys (selected h k)
    let w := BucketTail.mass h k xs ys
    lb≤total ∧ c-slack≤w ∧ w≤c ∧
      (BucketTail.weighted (BucketTail.approx h k) xs ys-
        (BucketTail.weighted (BucketTail.approx (2*h) k) xs ys+global h k a D M xs ys)).natAbs ≤
        slack*(2*h)^3 := by
  simpa only [totalMass,cost,massProduct h k a D M xs ys _ mp,globalEq h k a D M xs ys mp]
    using hashLookup h k a D M xs ys hp dp lb low

#print axioms translate
#print axioms globalEq
#print axioms lookup24
#print axioms productPairs
#print axioms massProduct
#print axioms correctionProduct
#print axioms coefficient
#print axioms readExact
end DyadicProducts

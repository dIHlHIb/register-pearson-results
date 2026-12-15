import ExponentUpper
namespace RegisterLimit
variable {N t E h k c j r n : Nat} {x y z : Int} {s : List Int}

theorem priceDown (N h : Nat) (e : x≤y) : price N h y≤price N h x := by
  have := Int.mul_le_mul_of_nonneg_right e (show 0≤(h:Int) by omega)
  unfold price;omega

def discount (N h c : Nat) := price N h c - price N h (c+1:Nat)
theorem discountBounds (N h c : Nat) :
    0≤discount N h c ∧ discount N h c≤(h:Int) := by
  unfold discount price
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

theorem supportPrice (N h c : Nat) (x : Int) :
    price N h c+(c:Int)*discount N h c ≤ price N h x+x*discount N h c := by
  obtain ⟨a,b⟩ := discountBounds N h c
  by_cases e : x≤c
  · have u := Int.mul_le_mul_of_nonneg_left b (show 0≤(c:Int)-x by omega)
    rw [Int.sub_mul,Int.sub_mul] at u
    by_cases f : discount N h c=0
    · have := priceDown N h e
      rw [f,Int.mul_zero,Int.mul_zero];omega
    unfold price discount at *
    simp only [price,Int.natCast_succ,Int.add_mul,Int.one_mul] at *
    omega
  have f := priceDown N h (show ((c+1:Nat):Int)≤x by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show (c:Int)+1≤x by omega) a
  rw [Int.add_mul,Int.one_mul] at u
  by_cases g : discount N h c=(h:Int)
  · rw [g]
    unfold discount price at g
    unfold price
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at g
    by_cases z : h=0
    · subst h;simp [price]
    omega
  unfold discount at *
  unfold price at *
  simp only [Int.natCast_succ,Int.add_mul,Int.one_mul] at *
  omega

theorem supportSum (N h c : Nat) (s : List Int) :
    (s.length:Int)*(price N h c + c*discount N h c) ≤ cost N h s + s.sum*discount N h c := by
  induction s with
  | nil => simp [cost]
  | cons a s ih =>
    have := supportPrice N h c a
    rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,costHead,List.sum_cons,
      Int.add_mul a];omega

def mix (N t c r h : Nat) : Int :=
  ((t-r:Nat):Int)*price N h c + (r:Int)*price N h (c+1:Nat)

theorem balanceLow (e : s.length=t) (w : s.sum≤(E:Int)) (eq : E=t*c+r)
    (le : r≤t) (N h : Nat) : mix N t c r h ≤ cost N h s := by
  have a := supportSum N h c s
  have u := Int.mul_le_mul_of_nonneg_right w (discountBounds N h c).1
  rw [e,Int.mul_add,←Int.mul_assoc] at a
  rw [eq,Int.natCast_add,Int.natCast_mul,Int.add_mul] at u
  have j : (t:Int)*price N h c≤cost N h s+r*discount N h c := by omega
  rw [discount,Int.mul_sub] at j
  rw [mix,show ((t-r:Nat):Int)=(t:Int)-r by omega,Int.sub_mul]
  omega
#print axioms balanceLow
def balanced (t c r : Nat) : List Int :=
  List.replicate (t-r) (c:Int) ++ List.replicate r ((c+1:Nat):Int)

theorem totalPrices (a b : Nat) (x y : Int) (f : Int → Int) :
    ((List.replicate a x ++ List.replicate b y).map f).sum =
      a*f x + b*f y := by
  induction a with
  | zero =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.replicate_succ,List.replicate_zero,List.nil_append,List.map_cons,List.sum_cons,
        Int.natCast_succ,Int.add_mul,Int.one_mul]
      simp only [List.replicate_zero,List.nil_append] at ih;omega
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons,List.sum_cons,ih,Int.natCast_succ,
      Int.add_mul,Int.one_mul];omega

theorem balancedPlan (eq : E=t*c+r) (le : r≤t) (hp : 1≤h) (hn : h≤N+1) :
    Plan N t E (mix N t c r h) := by
  refine ⟨h,balanced t c r,hp,hn,?_,?_,?_,?_⟩
  · simp [balanced];omega
  · intro x hx
    simp [balanced] at hx
    omega
  · have u := totalPrices (t-r) r c (c+1:Nat) id
    simp only [List.map_id_fun,id_eq] at u
    unfold balanced
    rw [u,eq,Int.natCast_add (t*c),Int.natCast_mul,Int.natCast_succ,Int.mul_add,Int.mul_one,
      show ((t-r:Nat):Int)=(t:Int)-r by omega,Int.sub_mul];omega
  unfold cost balanced mix
  rw [totalPrices];exact Int.le_refl _

#print axioms balancedPlan
end RegisterLimit

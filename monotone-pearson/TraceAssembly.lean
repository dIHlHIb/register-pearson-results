import TraceLane
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

def width (n : Nat) : List Lane → Nat
  | [] => 0
  | c::cs => c.len n+width n cs

def assemble (n : Nat) (f : Lane → Nat → Seq) : List Lane → Seq
  | [] => zero
  | c::cs => cat (c.len n) (f c n) (assemble n f cs)

def watts (cs : List Lane) := (cs.map Lane.power).sum
def answer (cs : List Lane) (i : Nat) := (cs.map (fun c => c.value i)).sum

theorem layout (n : Nat) (cs : List Lane) :
    let w := width n cs
    let y := assemble n Lane.wave cs
    AP y w (4*cs.length) ∧ total w y=0 ∧ total w (sq y)=watts cs ∧
    2*total w (assemble n Lane.text cs)=(w:Int) := by
  induction cs with
  | nil => exact ⟨.nil _,rfl,rfl,by simp [width,total]⟩
  | cons c cs ih =>
    obtain ⟨h,t,u,v⟩ := laneLaws c n
    obtain ⟨p,q,r,s⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 4];exact catAP h p
    · rw [width,assemble,totalCat,t,q,Int.add_zero]
    · rw [width,assemble,sqCat,totalCat,u,r]
      simp [watts]
    · rw [width,assemble,totalCat,Int.mul_add,v,s,Int.natCast_add]

theorem assembledValue (n i : Nat) (hi : i≤n) (cs : List Lane) (x : Seq)
    (fits : ∀ j, j<width n cs → x j=assemble n Lane.text cs j) :
    product x (assemble n Lane.wave cs) (width n cs) i=answer cs i := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have l (j : Nat) (hj : j<c.len n) : x j=c.text n j := by
      rw [fits _ (by rw [width];omega)];simp [assemble,cat,hj]
    have t (j : Nat) (hj : j<width n cs) :
        shift x (c.len n) j=assemble n Lane.text cs j := by
      rw [shift,fits _ (by rw [width];omega),assemble]
      exact congrFun (shiftCat _ _ _) j
    have a : product x (assemble n Lane.wave (c::cs)) (c.len n) i=
        product x (c.wave n) (c.len n) i := by
      apply congrSum;intro j hj; simp [assemble,cat,hj]
    rw [width,splitProduct,a,assemble,shiftCat,laneValue c x n i hi l,ih _ t]
    simp [answer]

theorem outputBinary (n : Nat) (cs : List Lane) (good : ∀ c ∈ cs, binary c.b) :
    binary (assemble n Lane.text cs) := by
  induction cs with
  | nil => exact fun i => .inl rfl
  | cons c cs ih =>
    have u := good c (by simp)
    intro i
    rw [assemble,cat]
    split
    · rw [Lane.text,cat]
      split
      · exact u i
      unfold flip
      rcases u (i-(c.h+n)) with h|h <;> omega
    exact ih (fun d hd => good d (by simp [hd])) _

theorem cyclic (b : Seq) (w i : Nat) :
    total w (shift (loop w b) i)=total w b := by
  induction i with
  | zero =>
    apply congrSum
    intro j hj
    simp [shift,loop,Nat.mod_eq_of_lt hj]
  | succ i ih =>
    have t := PatternBound.slide w i (loop w b)
    have eq : loop w b (i+w)=loop w b i := by simp [loop,Nat.add_mod]
    rw [eq,ih] at t
    omega

theorem synthesis (n : Nat) (cs : List Lane) (good : ∀ c ∈ cs, binary c.b) :
    let w := width n cs
    let y := assemble n Lane.wave cs
    let x := loop w (assemble n Lane.text cs)
    binary x ∧ AP y w (4*cs.length) ∧ total w y=0 ∧ total w (sq y)=watts cs ∧
    ∀ i, i≤n → 2*total w (shift x i)=(w:Int) ∧
      cov w (shift x i) y=(w:Int)*answer cs i := by
  intro w y x
  obtain ⟨h,t,u,v⟩ := layout n cs
  refine ⟨fun i => outputBinary n cs good _,h,t,u,?_⟩
  intro i hi
  constructor
  · rw [cyclic];exact v
  · have a := assembledValue n i hi cs x (by
      intro j hj;unfold x loop;rw [Nat.mod_eq_of_lt hj])
    rw [cov,t,Int.mul_zero,Int.sub_zero,←a]
    congr 1
    apply congrSum
    intro j _
    exact Int.mul_comm _ _

#print axioms layout
#print axioms assembledValue
#print axioms outputBinary
#print axioms cyclic
#print axioms synthesis
end TripleSearch.Trace

import ExponentProduct
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
open RegisterLower (Code Fits msg accum)
open Counting (count)
variable {t h N E D : Nat} {v c : Int} {s : List Int}

variable {H : Type} [Group H] {m d : Nat}
local instance batchProd (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def split (t : Nat) (e : Code G) (f : Code H) : Code (G×H) :=
  fun i a => if i<t then (e i a,0) else (0,f (i-t) a)

theorem splitSum (t m : Nat) (x : Nat → Nat) :
    count (t+m) x=count t x+count m (fun i => x (t+i)) := by
  induction m with
  | zero => simp [count]
  | succ n ih => rw [Nat.add_succ,count,ih,count,Nat.add_assoc]

theorem splitMsg (t m : Nat) (e : Code G) (f : Code H) (x : Nat → Nat) :
    msg (t+m) (split t e f) x=(msg t e x,msg m f (fun i => x (t+i))) := by
  have start (i : Nat) (le : i≤t) : msg i (split t e f) x = (msg i e x,0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (if i<t then (e i (x i),0) else (0,f (i-t) (x i)))+
        msg i (split t e f) x = _
      rw [if_pos (by omega),ih (by omega)]
      exact Prod.ext rfl (zero_add _)
  induction m with
  | zero => exact start _ (by omega)
  | succ n ih =>
    rw [Nat.add_succ]
    change (if t+n<t then (e (t+n) (x (t+n)),0) else (0,f (t+n-t) (x (t+n))))+
      msg (t+n) (split t e f) x = _
    rw [if_neg (by omega),ih,Nat.add_sub_cancel_left]
    exact Prod.ext (zero_add _) rfl

theorem Achieves.join (a : Achieves G t N D) (b : Achieves H m N d) :
    Achieves (G×H) (t+m) N (D+d) := by
  obtain ⟨e,y,r⟩ := a
  obtain ⟨f,z,s⟩ := b
  refine ⟨split t e f,fun p => y p.1+z p.2,?_⟩
  intro x hx
  have i := r x (fun j h => hx j (by omega))
  have j := s (fun i => x (t+i)) (fun j h => hx (t+j) (by omega))
  rw [splitMsg,splitSum]
  dsimp only
  omega

theorem exactBits (p : Exponent G E) : Achieves G (E-1) 1 0 := by
  apply registerUpper p
  refine ⟨1,List.replicate (E-1) 1,by omega,by omega,by simp,?_,?_,?_⟩
  · intro i hi;simp at hi;omega
  · have h := totalPrices (E-1) 0 1 0 id
    have eq : (List.replicate (E-1) (1:Int)).sum=((E-1:Nat):Int) := by simpa using h
    omega
  have h := totalPrices (E-1) 0 1 0 (price 1 1)
  simp only [List.replicate_zero,List.append_nil,show price 1 1 1=0 by decide,Int.mul_zero,
      Int.natCast_zero,Int.zero_mul,Int.add_zero] at h
  unfold cost;rw [h];omega
#print axioms Achieves.join
#print axioms exactBits
theorem binaryLower (hp : 1≤h) (le : ∀ x∈s, 0≤x) : (s.length:Int)-s.sum≤cost 1 h s := by
  induction s with
  | nil => simp [cost]
  | cons c s ih =>
    have low := ih (fun x hx => le _ (by simp [hx]))
    have a := le c (by simp)
    have p : 1-c≤price 1 h c := by
      unfold price
      by_cases g : h=1
      · rw [g,Int.natCast_one,Int.mul_one];omega
      omega
    rw [List.length_cons,List.sum_cons,costHead]
    omega

theorem bitFrontier (h : E≤t) : frontier 1 t E=(t:Int)-E := by
  have a := frontierIff.mp (binaryPlan 1 E t)
  rw [binaryCost,Nat.min_eq_left h,Int.natCast_one,Int.one_mul,
    show saving 1=1 by decide,Int.one_mul] at a
  obtain ⟨j,s,hp,_,e,g,u,b⟩ := frontierIff.mpr (Int.le_refl (frontier 1 t E))
  have := binaryLower hp g
  rw [e] at this;omega

/-- The uniform error term cannot be o(sqrt(order)). -/
theorem squareGap (b : Nat) (hp : 2≤b) :
    ∃ (G : Type) (g : Group G), g.elems.length=b*b ∧ Exponent G b ∧
      Achieves G (2*(b-1)) 1 0 ∧ frontier 1 (2*(b-1)) b=(b:Int)-2 := by
  letI : NeZero b := ⟨by omega⟩
  letI : Group (Fin b) := RegisterBridge.cyclicGroup b
  have e := cyclicExp b
  refine ⟨Fin b×Fin b,productGroup _ _,?_,prodExp e e.2.1,?_,?_⟩
  · rw [prodSize]
    have a : (Group.elems (G:=Fin b)).length=b := RegisterBridge.order b
    rw [a]
  · rw [show 2*(b-1)=b-1+(b-1) by omega]
    exact (exactBits e).join (exactBits e)
  rw [bitFrontier (by omega : b≤2*(b-1))];omega
#print axioms squareGap
end RegisterLimit

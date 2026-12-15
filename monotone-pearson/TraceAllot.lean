import TracePlan
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

def allot (U w : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | j+1 =>
    if 2^(j+1)*w≤U then (1,2^(j+1))
    else let p := allot U w j; (2*p.1,p.2)

theorem share (U w j : Nat) (small : w≤U) :
    let p := allot U w j
    p.1*p.2=2^j ∧ p.2*w≤U ∧ (p.1=1 ∨ p.1*U≤2*(2^j*w)) := by
  induction j with
  | zero => simp [allot,small]
  | succ j ih =>
    rw [allot]
    split
    · rename_i h; simp [h]
    · rename_i h
      obtain ⟨e,t,v⟩ := ih
      refine ⟨?_,t,.inr ?_⟩
      · simp only [Nat.mul_assoc,e,Nat.pow_succ];ac_rfl
      · change 2*(allot U w j).1*U≤2*(2^(j+1)*w)
        rcases v with v|v
        · rw [v,Nat.mul_one];omega
        rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc 2 _ U,Nat.mul_assoc 2 _ w]
        omega

def row (U j : Nat) (c : Channel) : List Lane :=
  let p := allot U c.w j
  List.replicate p.1 ⟨c.r*c.r,(p.2*c.a:Nat),c.b⟩

theorem copies (m : Nat) (l : Lane) :
    watts (List.replicate m l)=(m:Int)*l.power ∧
    ∀ i, answer (List.replicate m l) i=(m:Int)*l.value i := by
  induction m with
  | zero => simp [List.replicate,watts,answer]
  | succ m ih =>
    obtain ⟨u,v⟩ := ih
    unfold watts at u
    unfold answer at v
    simp only [watts,answer,List.replicate_succ,List.map_cons,List.sum_cons,u,v,
      Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact ⟨by omega,by intro i;omega⟩

theorem rowCost (U j : Nat) (c : Channel) (sm : c.w≤U) (bin : binary c.b) :
    let ls := row U j c
    (∀ l ∈ ls, binary l.b) ∧ ls.length*U≤U+2*(2^j*c.w) ∧
    watts ls≤((2*2^j*U*c.w:Nat):Int) ∧
    ∀ i, answer ls i=(2:Int)^j*c.read i := by
  let p := allot U c.w j
  have ⟨e,h,v⟩ := share U c.w j sm
  have lim : p.1*U≤U+2*(2^j*c.w) := by
    rcases v with a|a
    · change p.1=1 at a
      rw [a,Nat.one_mul];omega
    exact Nat.le_trans a (by omega)
  let l : Lane := ⟨c.r*c.r,(p.2*c.a:Nat),c.b⟩
  have ⟨s,t⟩ := copies p.1 l
  change (∀ f ∈ List.replicate p.1 l, binary f.b) ∧
    (List.replicate p.1 l).length*U≤U+2*(2^j*c.w) ∧
    watts (List.replicate p.1 l)≤_ ∧ _
  rw [s,List.length_replicate]
  refine ⟨?_,lim,?_,?_⟩
  · intro f hf
    have g := (List.mem_replicate.mp hf).2
    subst f; exact bin
  · have z : p.1*(2*(c.r*c.r*(p.2*c.a*(p.2*c.a)))) =
        2*2^j*(p.2*c.w)*c.w := by
      rw [←e];unfold p Channel.w;ac_rfl
    have r := Nat.mul_le_mul_right c.w (Nat.mul_le_mul_left (2*2^j) h)
    have b := Int.ofNat_le.mpr (Nat.le_trans (Nat.le_of_eq z) r)
    simpa only [l,Lane.power,Int.natCast_mul,Int.reduceNatCast] using b
  · intro i
    change answer (List.replicate p.1 l) i=_
    rw [t]
    have z : (p.1:Int)*((p.2*c.a:Nat):Int)=(2:Int)^j*c.a := by
      rw [←Int.natCast_mul,←Nat.mul_assoc,show p.1*p.2=2^j from e]
      rw [Int.natCast_mul,Int.natCast_pow];rfl
    rw [Channel.read,←Int.mul_assoc ((2:Int)^j),←z]
    simp only [l,Lane.value,Int.mul_assoc]

#print axioms share
#print axioms copies
#print axioms rowCost
end TripleSearch.Trace

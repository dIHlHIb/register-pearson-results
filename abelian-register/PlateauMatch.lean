import PlateauCore
import PlateauPrice

namespace Slope
open UniqueSum UniqueSum.Group
variable {N c r A C E D t : Nat} {G : Type} [Group G]

theorem strictPeel (rect : (r+1)*(c+1)=N+1) (p : StrictPrice N c r A C E)
    {l : List (RowN N G)} (s : Safe l) :
    ∃ good bad, l.Perm (good++bad) ∧ (∀ a∈good, a.r=r ∧ q a=c) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      E*bad.length + (A*r+C*c)*l.length + C ≤
        A*total RowN.r l + C*(Group.elems (G:=G)).length := by
  obtain ⟨_,ep,cp,localFee⟩ := p
  let keep := fun a : RowN N G => a.r=r ∧ q a=c
  let fee := fun a : RowN N G => A*a.r+C*q a-(A*r+C*c)
  have pair : N/(r+1)=c := by
    rw [Nat.mul_succ] at rect
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rw [Nat.mul_comm (c+1),Nat.mul_succ]
      omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm]; omega
  have point (a : RowN N G) :
      A*r+C*c ≤ A*a.r+C*q a ∧ (¬keep a → E ≤ fee a) := by
    have := a.fit
    have := a.len
    have lower := basicLevels a
    have rise := Nat.mul_le_mul_left C lower
    rcases localFee a.r (by omega) with h|h
    · have low : c≤q a := by rw [h,pair] at lower; exact lower
      refine ⟨Nat.add_le_add (by rw [h]; omega) (Nat.mul_le_mul_left C low),?_⟩
      intro bad
      have more : c+1≤q a := by unfold keep at bad; omega
      have := Nat.mul_le_mul_left C more
      rw [Nat.mul_succ] at this
      unfold fee
      rw [h]
      omega
    · unfold fee
      omega
  obtain ⟨good,bad,perm,fit,pairs,bill⟩ :=
    peel keep fee C E cp (fun a => (point a).2) _ l rfl s
  refine ⟨good,bad,perm,fit,pairs,?_⟩
  have sum (w : List (RowN N G)) :
      total fee w + (A*r+C*c)*w.length = A*total RowN.r w+C*total q w := by
    induction w with
    | nil => simp [total]
    | cons a w ih =>
      have z := (point a).1
      change fee a+total fee w+(A*r+C*c)*(w.length+1)=
        A*(a.r+total RowN.r w)+C*(q a+total q w)
      rw [Nat.mul_succ,Nat.mul_add A,Nat.mul_add C]
      have e : fee a = A*a.r+C*q a-(A*r+C*c) := rfl
      omega
  have up := Nat.mul_le_mul_left C (bound (Reach l))
  have := sum l
  omega

/-- The quantity b bounds the number of positions not forced to use
    the shared quantizer. Conditions concern only scalar parameters. -/
def Enough (t c r D M A C E : Nat) :=
  ∀ b : Nat, b≤t → E*b + (A*r+C*c)*t+C ≤ A*(2*D)+C*M →
    2≤t-b ∧ (M+2*b ≤ 2*(c*(t-b)) ∨ (M≤2*(c*(t-b)) ∧ 4*b≤M))

theorem restricted {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works t N D e dec)
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1) (p : StrictPrice N c r A C E)
    (limit : Enough t c r D (Group.elems (G:=G)).length A C E) :
    r*t ≤ 2*D ∧ ∃ d : G, Generates d ∧ ∃ good bad : List (Nat → G),
      ((List.range t).map e).Perm (good++bad) ∧ (∀ f∈good, Aligned N r d f) ∧
      E*bad.length+(A*r+C*c)*t+C ≤ A*(2*D)+C*(Group.elems (G:=G)).length := by
  obtain ⟨l,len,s,v,z,b,labels⟩ := labeledWitness works
  obtain ⟨g,h,perm,eq,pairs,bill⟩ := strictPeel rect p s
  have ct := perm.length_eq
  rw [List.length_append] at ct
  rw [len] at bill
  have ub := Nat.mul_le_mul_left A b
  have cap : E*h.length+(A*r+C*c)*t+C ≤ A*(2*D)+C*(Group.elems (G:=G)).length := by omega
  obtain ⟨two,vol⟩ := limit h.length (by omega) cap
  rw [show t-h.length=g.length by omega] at two vol
  have ss := safe_perm perm s
  have reg := allClean hc rect eq
  obtain ⟨d,straight⟩ := Dual.common (safe_head ss) two reg pairs
  have full (a : RowN N G) (ha : a∈g) : Full c r a d :=
    ⟨(eq a ha).1,(eq a ha).2,reg a ha,straight a ha⟩
  obtain ⟨large,gen,forms⟩ := fullDominates hc rect full ss (valid_perm perm v)
    (by rw [←basesPerm perm,z]) two vol
  rw [←perm.length_eq,len] at large
  refine ⟨large,d,gen,g.map RowN.f,h.map RowN.f,?_,?_,by simpa using cap⟩
  · have order := perm.map RowN.f
    rw [List.map_append,labels] at order
    exact (List.reverse_perm (l:=List.range t) |>.symm |>.map e).trans order
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact forms a ha

#print axioms strictPeel
#print axioms restricted
end Slope

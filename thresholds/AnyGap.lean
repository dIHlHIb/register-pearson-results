import Envelope
import Fixed
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

theorem atMost (ok : Solves s (i+2) (j+2)) (l : k≤i) : j+1≤floorZ s k := by
  obtain ⟨q,x,y,c,p,r,e⟩ := attain s k
  by_cases z : j+1≤floorZ s k
  · exact z
  exact (separation.mp ok q _ _ _ _ p r (by omega) (by omega)).elim

/-- H(k) is any covered column height. Taking the maximum j+1 over
    queries with i≥k counts each cell of the union once. -/
theorem joint (s : List (Gate w)) (H : Nat → Nat)
    (covered : ∀ k, k≤s.length → H k>0 →
      ∃ i j, k≤i ∧ H k≤j+1 ∧ Solves s (i+2) (j+2)) :
    s.length+1+total H (s.length+1) ≤ size s := by
  have aux (n : Nat) (l : n≤s.length+1) : total H n ≤ total (floorZ s) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      specialize ih (by omega)
      rw [total,total]
      by_cases e : H n>0
      · obtain ⟨_,_,a,b,h⟩ := covered n (by omega) e
        have := atMost h a;omega
      omega
  have := aux _ (Nat.le_refl _)
  have := envelope s;omega

theorem rectangleCost (ok : Solves s (i+2) (j+2)) :
    s.length+1+(i+1)*(j+1) ≤ size s := by
  have bound : i<s.length := by
    have := atMost ok (k:=s.length)
    have := lastZero s;omega
  have sum (n : Nat) : min n (i+1)*(j+1) ≤ total (floorZ s) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total]
      by_cases h : n≤i
      · have := atMost ok h
        rw [Nat.min_eq_left (by omega : n+1≤i+1),Nat.succ_mul]
        rw [Nat.min_eq_left (by omega : n≤i+1)] at ih
        omega
      rw [Nat.min_eq_right (by omega : i+1≤n+1)]
      rw [Nat.min_eq_right (by omega : i+1≤n)] at ih
      omega
  have x := sum (s.length+1)
  rw [Nat.min_eq_right (by omega : i+1≤s.length+1)] at x
  have := envelope s;omega

def idle (w : Nat) [NeZero w] : Nat → List (Gate w)
  | 0 => []
  | n+1 => (fun _ _ => 0)::idle w n

@[simp] theorem idleLen (n : Nat) : (idle w n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [idle,ih]

theorem idleReach {q : Fin w} (p : Reach (idle w k) q a b) : q=0 := by
  cases k with
  | zero => cases p;rfl
  | succ k => cases p <;> rfl

theorem idleSize (k : Nat) : size (idle w k)≤k+1 := by
  induction k with
  | zero => simp [idle,sizeEmpty]
  | succ k ih =>
    have top : used (idle w (k+1)) ≤ 1 := by
      apply embed id
      · rintro _ _ ⟨q,x,y,e,r⟩
        rw [←e,idleReach r];exact Nat.zero_lt_succ _
      exact fun _ _ _ _ _ _ e => e
    rw [idle,size];rw [idle] at top;omega

theorem project {q : Fin w} (p : Reach (s++idle w k) q a b) :
    ∃ x y, Reach s q x y ∧ x≤a ∧ y≤b := by
  induction s generalizing q a b with
  | nil =>
    rw [List.nil_append] at p
    rw [idleReach p]
    exact ⟨_,_,.start,by omega,by omega⟩
  | cons g s ih =>
    rw [List.cons_append] at p
    cases p with
    | one r =>
      obtain ⟨_,_,f,u,v⟩ := ih r
      exact ⟨_,_,.one f,by omega,v⟩
    | zero r =>
      obtain ⟨_,_,f,u,v⟩ := ih r
      exact ⟨_,_,.zero f,u,by omega⟩

theorem extendSize (s : List (Gate w)) (k : Nat) :
    size (s++idle w k)≤size s+k := by
  induction s with
  | nil => rw [List.nil_append,sizeEmpty];have := idleSize (w:=w) k;omega
  | cons g s ih =>
    have u : used ((g::s)++idle w k) ≤ used (g::s) := by
      apply sumLE
      rintro _ _ ⟨q,_,_,e,p⟩
      obtain ⟨_,_,f,_,_⟩ := project p
      exact ⟨_,_,_,e,f⟩
    rw [List.cons_append,size,size];rw [List.cons_append] at u;omega

theorem arbitraryGap (len : i+j+1≤t) (room : min i j+2≤w) :
    ∃ s : List (Gate w), s.length=t ∧ Solves s (i+2) (j+2) ∧
      size s=t+1+(i+1)*(j+1) := by
  obtain ⟨s,l,h,z⟩ := fixedTight (w:=w) (A:=i+1) (B:=j+1) (t:=i+j+1)
    (by omega) (by omega) (by omega) (by omega)
  let k := t-(i+j+1)
  have a : (s++idle w k).length=t := by simp [k,l];omega
  have b : Solves (s++idle w k) (i+2) (j+2) := by
    obtain ⟨f,d⟩ := h
    refine ⟨f,?_⟩
    intro q x y p
    obtain ⟨_,_,r,u,v⟩ := project p
    exact ⟨fun _ => (d _ _ _ r).1 (by omega),fun _ => (d _ _ _ r).2 (by omega)⟩
  have := rectangleCost b
  have := extendSize s k
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at z ⊢
  refine ⟨_,a,b,?_⟩
  have low := rectangleCost b
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at low
  unfold k at *;omega

#print axioms joint
#print axioms rectangleCost
#print axioms arbitraryGap
end GridCost

import StablePrice
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def Quantizes (p : Nat) (q : Nat → Int) :=
  q 0=0 ∧ q 255=4 ∧ (∀ i j, i≤j → j≤255 → q i≤q j) ∧
    ∀ i j : Nat, i≤255 → j≤255 → 12*((i:Int)-j)≤612+(p:Int)*(q i-q j)

theorem gridPrice (h : Calibrated Q s) {p : Nat} (c : 612≤p) (g : Graded Q f)
    (u : ¬UpperHit Q p f) (v : ¬LowerHit Q p f) :
    Quantizes p (grade Q f) ∧ p≤624 := by
  let q := grade Q f
  have zero : q 0=0 := by
    have := h.big
    unfold q grade
    rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  have hi : q 255=4 := g.2
  have bound (i j : Nat) (l : i≤255) (k : j≤255) :
      12*((i:Int)-j)≤612+(p:Int)*(q i-q j) := by
    have w := (g.1.diff h.big l k).2
    change -4≤q i-q j ∧ q i-q j≤4 at w
    by_cases e : q i=q j
    · have := g.same h l k e
      rw [e,Int.sub_self,Int.mul_zero];omega
    apply Int.le_of_not_gt;intro no
    by_cases d : q i<q j
    · apply v
      let m := (q j-q i).toNat
      have E : q i-q j= -(m:Int) := by unfold m;omega
      rw [E,Int.mul_neg] at no
      exact ⟨m,by omega,by omega,g,_,i,j,l,k,E,by omega,rfl⟩
    apply u
    let m := (q i-q j).toNat
    have E : q i-q j=(m:Int) := by unfold m;omega
    rw [E] at no
    refine ⟨m,by omega,by omega,g,_,i,j,l,k,E,?_,rfl⟩
    rcases show m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega with eq|eq|eq|eq <;> rw [eq] at no ⊢ <;> omega
  have inc (i j : Nat) (l : i≤j) (k : j≤255) : q i≤q j := by
    apply Int.le_of_not_gt
    intro a
    have b := bound j i k (by omega)
    have := Int.mul_le_mul_of_nonneg_left (show q j-q i≤ -1 by omega) (show (0:Int)≤p by omega)
    rw [Int.mul_neg,Int.mul_one] at this
    have : i≠j := by intro r;rw [r] at a;omega
    omega
  refine ⟨⟨zero,hi,inc,bound⟩,?_⟩
  have step : ∃ i j, i+1=j ∧ j≤255 ∧ q i<q j := by
    apply Classical.byContradiction;intro n
    have flat (j : Nat) (l : j≤255) : q j≤q 0 := by
      induction j with
      | zero => omega
      | succ j ih =>
        have : ¬q j<q (j+1) := fun x => n ⟨j,j+1,rfl,l,x⟩
        have := ih (by omega);omega
    have := flat 255 (by decide);omega
  obtain ⟨i,j,l,b,e⟩ := step
  have := bound i j (by omega) b
  have := Int.mul_le_mul_of_nonneg_left (show q i-q j≤ -1 by omega) (show (0:Int)≤p by omega)
  rw [Int.mul_neg,Int.mul_one] at this;omega

theorem gridBulk (h : Calibrated Q s) (fit : ExactFit Q s) :
    ∃ p, 612≤p ∧ p≤624 ∧ Large s (4*Q-301) (fun f => Graded Q f ∧ Quantizes p (grade Q f)) := by
  obtain ⟨p,c,a,b⟩ := prices h fit
  have := h.big
  have first := ((forwardRows h).refine (k:=4*Q-229) (m:=41) (Q:=fun f => ¬UpperHit Q p f)
    (by intro v;exact a (v.reduce (Nat.le_refl _) (fun _ y => Classical.byContradiction y.2))) (by omega))
  have second := (first.refine (k:=4*Q-301) (m:=73) (Q:=fun f => ¬LowerHit Q p f)
    (by intro v;exact b (v.reduce (Nat.le_refl _) (fun _ y => Classical.byContradiction y.2))) (by omega))
  have res := second.reduce (Nat.le_refl _) (Q:=fun f => Graded Q f ∧ Quantizes p (grade Q f) ∧ p≤624)
    (fun _ e => ⟨e.1.1,gridPrice h c e.1.1 e.1.2 e.2⟩)
  refine ⟨p,c,?_,res.reduce (Nat.le_refl _) (fun _ y => ⟨y.1,y.2.1⟩)⟩
  obtain ⟨t,_,l,u⟩ := res
  cases t with
  | nil => simp at l;omega
  | cons f t => exact (u f (by simp)).2.2

#print axioms gridBulk
end RegisterLimit.Readout

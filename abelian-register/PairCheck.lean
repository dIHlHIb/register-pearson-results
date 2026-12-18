import Worth
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

def TestPair (Q : Nat) (f g : Row) :=
  ∀ z x d : Int, Offer [f,g] z false x → (z+d)%(16*(Q:Int))=0 →
    d%2=0 → 0≤d → d≤8*(Q:Int) → x+50*d≤122

theorem testPair (a : Large v (2*Q+31) Sized) (V : ∀ f∈v,Few f 5)
    (b : Within [f,g] v) (T : Sharp (16*(Q:Int)) (u++v))
    (F : Offer u 0 false (51*(u.length:Int)-22)) : TestPair Q f g := by
  obtain ⟨r,E⟩ := b
  have h : ∀ i∈r,Few i 5 := fun i l => V _ (E.subset (List.mem_append.mpr (.inr l)))
  obtain ⟨c,t,m,P,S,N⟩ := (reserve (Q:=Q) h (a.after E (by simp))).1
  have W : ([f,g]++(t++m)).Perm v := (P.append_left _).trans E
  intro z x d p k e l r
  have A := S d (by omega) (by omega)
  unfold Move at A
  rw [Int.one_mul,if_pos l,show wire c d=false by simp [wire,e]] at A
  obtain ⟨y,Y,L⟩ := F.add (p.add (A.add N))
  have H := T.perm (W.append_left u) Y (by
    simp only [Int.zero_add,Int.add_zero];exact Int.dvd_iff_emod_eq_zero.mpr k)
  simp only [List.length_append,List.length_cons,List.length_nil] at H
  omega

theorem TestPair.fixed (h : TestPair Q f g) (q : 64≤Q) (k : L=0 ∨ L=2)
    (even : z%2=0) (P : Offer [f,g] z false (102+52*L))
    (N : Offer [f,g] (-z) false (102-52*L)) :
    z%(16*(Q:Int))=L%(16*(Q:Int)) := by
  let M := 16*(Q:Int)
  let d := z%M
  have m : 0<M := by unfold M;omega
  have l : 0≤d := Int.emod_nonneg _ (by omega)
  have r : d<M := Int.emod_lt_of_pos _ m
  have e : d%2=0 := by
    unfold d
    rw [Int.emod_emod_of_dvd z (show (2:Int) ∣ M from ⟨8*Q,by unfold M;omega⟩),even]
  have D : M ∣ z-d := congrDiff.mp (by unfold d;simp)
  have u : M=16*(Q:Int) := rfl
  rw [Int.emod_eq_of_lt (show 0≤L by omega) (show L<16*(Q:Int) by omega)]
  change d=L
  by_cases w : d≤8*(Q:Int)
  · have B := h _ _ d N (Int.dvd_iff_emod_eq_zero.mp
      (by rw [show -z+d= -(z-d) by omega];exact Int.dvd_neg.mpr D)) e l w
    by_cases j : d=0
    · have A := h _ _ 0 P (by rw [Int.add_zero];exact j) (by decide) (by decide) (by omega)
      omega
    omega
  have A := h _ _ (M-d) P (Int.dvd_iff_emod_eq_zero.mp
    (by rw [show z+(M-d)=(z-d)+M by omega];exact Int.dvd_add D (Int.dvd_refl _)))
    (by omega) (by omega) (by omega)
  omega

def LinkedSteps (Q : Nat) (v : List Row) :=
  ∀ f g, Within [f,g] v → ∀ x y b, Plays f x 52 52 b → Plays g y 52 52 b →
    x%2=y%2 → x%(16*(Q:Int))=y%(16*(Q:Int)) ∧
      (x+x)%(16*(Q:Int))=2%(16*(Q:Int))

theorem pairedAlignment (q : 64≤Q) (h : ∀ f g, Within [f,g] v → TestPair Q f g) :
    LinkedSteps Q v := by
  intro f g e x y b X Y p
  have T := h _ _ e
  have P := X.2.1.add Y.2.1
  have N := X.2.2.add Y.2.2
  have A := X.2.1.add Y.2.2
  have B := X.2.2.add Y.2.1
  rw [Bool.xor_self] at P N A B
  rw [show -x+ -y= -(x+y) by omega] at N
  rw [show -x+y= -(x+ -y) by omega] at B
  have E := T.fixed (L:=0) q (Or.inl rfl) (by omega) A B
  have F := T.fixed (L:=2) q (Or.inr rfl) (by omega) P N
  have G : x%(16*(Q:Int))=y%(16*(Q:Int)) := congrDiff.mpr
    (Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_eq_add_neg,E];simp))
  exact ⟨G,(congrPlus rfl G).trans F⟩

#print axioms pairedAlignment
end RegisterLimit.Readout.Cut

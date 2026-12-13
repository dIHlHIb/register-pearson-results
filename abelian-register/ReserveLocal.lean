import ReserveExact
import PhaseExact

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {b g : List (Row G)} {J D : Nat}

def Test (d : G) (a : Row G) (J : Nat) :=
  ∀ x y m, x≤255 → y≤255 → m≤J → a.f x=mul (-d) m+a.f y →
    x+32*min m 2≤y+31

theorem localTest (safe : Safe ((a::b)++g)) (valid : Valid ((a::b)++g) D)
    (zero : bases ((a::b)++g)=0) (coins : ∀ a∈g, Coin d a)
    (room : Ready g ((a::b).length+J))
    (cost : 2*D≤31*((a::b)++g).length)
    (bounds : ∀ u∈b, u.r≤223)
    (caps : ∀ u∈b, ∀ x, B u x → ∃ i, i≤J ∧ x=mul d i) : Test d a J := by
  intro x y m hx hy hm eq
  obtain ⟨j,u,v,h,top,c⟩ := prepaid (m-2) (by omega : m-2≤J) false
    (fun u hu _ => bounds u hu) caps
  simp only [offsets,Bool.false_eq_true,if_false,rightZero] at h
  rw [normal] at c
  have := room.2.1
  have span := (straightSpan (d:=d) (fun u hu => (coins u hu).2.1)).1
  have inj (i j : Nat) (lt : i<j) (le : j≤14) : mul d i≠mul d j :=
    injSpan (safe_tail safe) span i j lt (by omega)
  have bound := room.1
  rw [List.length_cons] at bound
  obtain ⟨w,z,t,charge⟩ := flex coins inj room (m+j) (by simp only [List.length_cons]; omega)
  have lead := Raw.cons (a:=a) hx hy eq h
  rw [←mul_add] at lead
  have combined := rawAppend lead t
  rw [add_comm,opposite] at combined
  have loss := rawCost valid zero combined
  rw [List.length_append,List.length_cons] at cost
  have := coinSize coins
  omega

private theorem edge (low : a.r≤31)
    (caps : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i)
    (x y : Nat) (ij : x≤y) (hy : y≤255) (close : y≤x+32) :
    ∃ i j z, i≤J ∧ j≤J ∧ mul d i+(z+a.f x)=mul d j+(z+a.f y) := by
  have pt (u v : Nat) (hi : u≤255) (lt : v+a.r<u) :
      ∃ n, n≤J ∧ a.f u=mul d n+(a.base+a.f v) := by
    let h := delta (a.f u) (a.base+a.f v)
    have mem : B a h := Or.inr ⟨u,v,⟨hi,by omega,(delta_spec _ _).symm⟩,lt⟩
    obtain ⟨n,k,eq⟩ := caps _ mem
    exact ⟨n,k,(delta_eq _ _ _).mp eq⟩
  by_cases front : y≤223
  · obtain ⟨i,k,p⟩ := pt 255 x (by decide) (by omega)
    obtain ⟨j,l,q⟩ := pt 255 y (by decide) (by omega)
    exact ⟨i,j,a.base,k,l,p.symm.trans q⟩
  obtain ⟨i,k,p⟩ := pt x 0 (by omega) (by omega)
  obtain ⟨j,l,q⟩ := pt y 0 (by omega) (by omega)
  exact ⟨j,i,0,l,k,by rw [zero_add,zero_add,p,q,←add_assoc,add_comm (mul d j),add_assoc]⟩

theorem shape (low : a.r≤31) (test : Test d a J)
    (caps : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i)
    (two : d+d≠0) : Phase 255 31 d a.f := by
  have check (x y : Nat) (ij : x≤y) (hy : y≤255) (close : y≤x+32) :
      a.f y=a.f x ∨ a.f y=d+a.f x := by
    obtain ⟨i,j,z,b,c,eq⟩ := edge low caps x y ij hy close
    by_cases le : i≤j
    · have move := flip le eq
      have := test y x (j-i) hy (by omega) (by omega) move
      rw [show j-i=0 by omega] at move
      exact Or.inl (by simpa [mul,zero_add] using move)
    have move := flip (by omega : j≤i) eq.symm
    have := test x y (i-j) (by omega) hy (by omega) move
    rw [show i-j=1 by omega] at move
    simp only [mul,rightZero] at move
    right
    rw [move,←add_assoc,add_comm d,neg_add,zero_add]
  apply phaseTable (by decide) check _ two
  intro i top
  exact (check i _ (by omega) top (by omega)).resolve_left (a.sep _ i top (by omega))

theorem flat (h : Phase 255 31 d a.f) : 31≤a.r ∧ (a.r≤31 → a.base=0) := by
  obtain ⟨s,hs,form⟩ := h
  have e : a.f (63-s)=a.f (32-s) := by
    rw [form _ (by omega),form (32-s) (by omega),Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
  have lo : 31≤a.r := by
    apply Nat.le_of_not_gt
    exact fun small => a.sep (63-s) (32-s) (by omega) (by omega) e
  refine ⟨lo,?_⟩
  intro hi
  apply Classical.byContradiction
  intro nz
  exact a.strong nz (63-s) (32-s) (by omega) (by omega) e

#print axioms localTest
#print axioms shape
end Slope.Reserve

import WeightThird
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {S : G → Prop} {p : List G} {d L N : Nat}

def Side (S : G → Prop) (p : List G) := ∀ u∈p, S u
def Budget (g : G) (S : G → Prop) (w L d : Nat) (F : V G) :=
  ∀ p, Side S p → ∀ i, L<d+i+w*p.length → powD g i (traceX p F)=nilV

theorem dx (u : G) (F : V G) : diff u F=dr u F := by
  funext x;unfold diff dr plusV tr;rw [add_comm u]
theorem traceLin (p : List G) : Lin (traceX p) := by
  induction p with
  | nil => exact idLin
  | cons x p ih =>
    have eq : traceX (x::p)=fun A => dr x (traceX p A) := by funext A;rw [traceX,dx]
    rw [eq];exact (drLin _).comp ih

theorem Budget.stop (a : Budget g S w L d F) (one : F 0=true) : d≤L := by
  by_cases l : d≤L
  · exact l
  have e : F=nilV := a [] (by simp [Side]) 0 (by simp;omega)
  rw [e] at one;contradiction

theorem Budget.zero : Budget g S w L d nilV := by
  intro p _ i _;rw [(traceLin _).base,(powLin _ _).base]
theorem Budget.weaken (a : Budget g S w L d F) (le : j≤d) : Budget g S w L j F :=
  fun p s i h => a p s i (by omega)
theorem Budget.plus (a : Budget g S w L d F) (b : Budget g S w L d Q) :
    Budget g S w L d (plusV F Q) := by
  intro p s i u
  rw [(traceLin _).add,(powLin _ _).add,a p s i u,b p s i u,cancelV]
theorem Budget.move (a : Budget g S w L d F) (x : G) : Budget g S w L d (tr x F) := by
  intro p s i u;rw [(traceLin _).move,(powLin _ _).move,a p s i u,(trLin _).base]
theorem Budget.main (a : Budget g S w L d F) (j : Nat) :
    Budget g S w L (d+j) (powD g j F) := by
  intro p s i u;rw [(traceLin _).pow,←power];exact a p s _ (by omega)
theorem Budget.side (a : Budget g S w L d F) (sh : S h) :
    Budget g S w L (d+w) (dr h F) := by
  intro p s i u
  have side : Side S (h::p) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|t
    · exact sh
    exact s _ t
  have eq := a (h::p) side i (by rw [List.length_cons,Nat.mul_succ];omega)
  rwa [traceX,←traceMove,dx] at eq

theorem panelApprox (ax : Panel g S) (a : Budget g S w L d F)
    (e : Nat → G) (fit : j*r≤N) (l : j≤2*w) :
    ∃ A, Lives e N r F A ∧ Budget g S w L (d+j) (plusV F A) := by
  let W (B : V G) := ∃ A, Lives e N r F A ∧ Budget g S w L (d+j) (plusV B A)
  have sm (B : V G) (t : Budget g S w L (d+j) B) : W B :=
    ⟨nilV,fun _ s => by contradiction,by rwa [vn]⟩
  have cl : Closed W := by
    rintro B C ⟨A,u,v⟩ ⟨D,x,y⟩
    exact ⟨plusV A D,u.plus x,by rw [vshuffle];exact v.plus y⟩
  change W F
  apply Classical.byContradiction
  intro no
  obtain ⟨U,c,s,q,o,f,p⟩ := mark (sm _ Budget.zero) cl no
  have lo : powD g j c=nilV := by
    funext x
    exact Tag.off q o (s _ (sm _ ((a.main j).move x))) (markPow q p g j x)
  have hi (u) (hu : S u) : powD g (j-w) (dr u c)=nilV := by
    funext x
    have z := (((a.side hu).main (j-w)).move x).weaken (show d+j≤d+w+(j-w) by omega)
    exact Tag.off q o (s _ (sm _ z)) (markPow q (markStep q p u) g (j-w) x)
  have two (u) (hu : S u) : Still S (dr u c) := by
    intro v hv
    funext x
    have z := (((a.side hu).side hv).move x).weaken (show d+j≤d+w+w by omega)
    exact Tag.off q o (s _ (sm _ z)) (markStep q (markStep q p u) v x)
  obtain ⟨x,y,u,v,k⟩ := spacing ax two lo hi f e
    (r:=r) (n:=N) (by rw [Nat.max_eq_left (by omega : 2*(j-w)≤j)];exact fit)
  have t : W (tr (delta (e x) (e y)) F) :=
    ⟨tr (delta (e x) (e y)) F,fun z m => ⟨x,y,u,v,m⟩,by rw [cancelV];exact Budget.zero⟩
  have := Tag.off q o (s _ t) (p _)
  rw [k] at this;contradiction
#print axioms panelApprox

end RegisterLimit.Weighted

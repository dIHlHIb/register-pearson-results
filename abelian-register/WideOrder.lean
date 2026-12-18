import FreeExact
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

/-- Only valid bytes are ever tested. Clip the unused tail to avoid making
    any assumption on table values outside the domain. -/
def onBytes (f : Row) : Row := ⟨fun i => f.m (min i 255), f.bit⟩

theorem onBytesTrace (f : Row) : Traces f (onBytes f) := by
  intro i j l r a b
  simp [onBytes,Nat.min_eq_left l,Nat.min_eq_left r,a,b]

theorem sharpBytes (h : Sharp M s) : Sharp M (s.map onBytes) := by
  have g : Gauge M 1 0 onBytes := by
    intro f
    refine ⟨rfl,?_⟩
    intro i j l r
    simp [onBytes,Nat.min_eq_left l,Nat.min_eq_left r]
  intro x d q w
  obtain ⟨z,v,e⟩ := g.back (by simp) q
  rw [List.length_map]
  apply h v
  simp only [Int.mul_one,ite_self,Int.add_zero] at e
  exact Int.dvd_iff_emod_eq_zero.mpr (e.symm.trans (Int.dvd_iff_emod_eq_zero.mp w))

def ByteLevels (q : Nat → Int) := ∀ b : Nat → Bool, Sized (onBytes ⟨q,b⟩)

/-- The only modular information used to order the five levels is modulo
    eight. Once the levels themselves lie in [0,4], centering fixes them. -/
theorem liftLevels (h : Calibrated Q s) (p : Graded Q f) : ByteLevels (grade Q f) := by
  intro b
  let g := onBytes ⟨grade Q f,b⟩
  have B (i : Nat) : 0≤g.m i ∧ g.m i≤4 := p.bounds h.big (Nat.min_le_right _ _)
  have z : g.m 0=0 := by
    change grade Q f 0=0
    have := h.big
    unfold grade
    rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  have e : g.m 255=4 := p.2
  have c : coord g=g.m := by
    funext i
    have := B i
    unfold coord center10;omega
  refine ⟨g,⟨?_,?_,?_⟩,by rw [c]⟩
  · obtain ⟨a,t,k,m,r⟩ := p.1.1
    refine ⟨a,t,k,m,?_⟩
    intro i j l u
    have d := congrDown (p.1.diff h.big l (j:=j) (by omega)).1 (downEight h)
    change a (grade Q f (min i 255)-grade Q f (min j 255))=false
    rw [Nat.min_eq_left l,Nat.min_eq_left (show j≤255 by omega),k _ _ d.symm]
    exact r i j l u
  · intro i j _ _
    have := B i;have := B j
    unfold center10;omega
  unfold widthEnd center10;omega

theorem orderedAxis (h : TightFit Q s) : Commonly Q s (4*Q-190) ByteLevels := by
  obtain ⟨r,a,e,H⟩ := wideCalibrate h
  apply commonAxis _ H e
  · exact (forwardRows H).reduce (by have := h.big;omega)
      (fun _ p => ⟨p,liftLevels H p⟩)
  intro q q' g u b
  have E : onBytes ⟨q',b⟩=onBytes ⟨q,b⟩ := by
    unfold onBytes
    exact congrArg (fun v => Row.mk v b) (funext (fun i => g _ (Nat.min_le_right i 255)))
  rw [E]
  exact u b

#print axioms orderedAxis
end RegisterLimit.Readout.Cut

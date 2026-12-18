import StableMap
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def Commonly (Q : Nat) (s : List Row) (n : Nat) (P : (Nat → Int) → Prop) :=
  ∃ r w : Int, r%2=1 ∧ (16*(Q:Int)) ∣ w+w ∧ Large s n (fun f => P (projected Q r w f))

theorem commonAxis {P : (Nat → Int) → Prop}
    (stable : ∀ q q', (∀ i, i≤255 → q' i=q i) → P q → P q')
    (h : Calibrated Q (s.map (scaleTable r))) (e : (a*r)%(16*(Q:Int))=1)
    (v : Large (s.map (scaleTable r)) (n+1) (fun f => Graded Q f ∧ P (grade Q f))) :
    Commonly Q s n P := by
  obtain ⟨d,b,m,p⟩ := anchors h
  have R : Ruler Q d b (s.map (scaleTable r)) := ⟨h,m,p⟩
  obtain ⟨w,z,u⟩ := R.axis v (fun _ e => e.1)
  obtain ⟨j,I⟩ := R.inverse z
  refine ⟨r*j,-(w*j),?_,?_,?_⟩
  · rw [Int.mul_emod,invertOdd e,invertOdd I];decide
  · obtain ⟨k,t⟩ := z
    exact ⟨-(k*j),by rw [Int.mul_neg,←Int.mul_assoc,←t,Int.add_mul];omega⟩
  exact (Large.back _ u).reduce (Nat.le_refl _) (fun f y =>
    stable _ _ (fun i l => projectEq y.1.1 h.big y.2 z I l) y.1.2)

def FiveLevels (q : Nat → Int) :=
  q 0=0 ∧ q 255=4 ∧ (∀ i, i≤255 → 0≤q i ∧ q i≤4) ∧
  ∀ i j, i≤255 → j≤255 → q i=q j → i≤j+51

theorem fiveStable (h : TightFit Q s) : Commonly Q s (4*Q-190) FiveLevels := by
  obtain ⟨r,a,e,H⟩ := wideCalibrate h
  apply commonAxis _ H e
  · refine (forwardRows H).reduce (by have := h.big;omega) ?_
    intro f p
    refine ⟨p,?_,p.2,fun _ l => p.bounds h.big l,fun _ _ l k => p.same H l k⟩
    unfold grade
    have := h.big
    rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  rintro q q' g ⟨z,t,k,l⟩
  refine ⟨(g 0 (by decide)).trans z,(g 255 (by decide)).trans t,?_,?_⟩
  · intro i v;rw [g i v];exact k i v
  intro i j a b;rw [g i a,g j b];exact l _ _ a b

theorem uniformGrid (h : TightFit Q s) (fit : ExactFit Q s) :
    ∃ p, 612≤p ∧ p≤624 ∧ Commonly Q s (4*Q-302) (Quantizes p) := by
  obtain ⟨r,a,e,H⟩ := wideCalibrate h
  have v : ExactFit Q (s.map (scaleTable r)) := by
    obtain ⟨dec,ok⟩ := fit
    refine ⟨fun y b => dec (a*y%(16*(Q:Int))) b,?_⟩
    intro x d b u
    obtain ⟨l,q,rfl⟩ := scaleBack u
    dsimp only;rw [undoWide e];exact ok _ _ _ q
  obtain ⟨p,j,m,u⟩ := gridBulk H v
  refine ⟨p,j,m,commonAxis ?_ H e (by rwa [show 4*Q-302+1=4*Q-301 by have := h.big;omega])⟩
  rintro q q' g ⟨z,t,k,l⟩
  refine ⟨(g 0 (by decide)).trans z,(g 255 (by decide)).trans t,?_,?_⟩
  · intro i j a b;rw [g i (by omega),g j b];exact k _ _ a b
  intro i j a b;rw [g i a,g j b];exact l _ _ a b

#print axioms fiveStable

#print axioms uniformGrid
end RegisterLimit.Readout

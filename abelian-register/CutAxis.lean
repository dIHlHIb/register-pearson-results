import CutPrices
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {A : Int} {B : Bool}

theorem reserves (h : Calibrated Q s) (fit : ExactFit Q s)
    (few : missing (fun f => Quiet f.m) s≤33) : Reserves Q s := by
  obtain ⟨p,_,y,H⟩ := gridBulk h fit
  have L := commonPart H few
  have P : Large s 57 (fun f => Graded Q f ∧ Aligned52 (grade Q f)) := by
    have := h.big
    refine L.reduce (by omega) ?_
    rintro f ⟨⟨g,u⟩,z⟩
    have q : Quiet (grade Q f) := by unfold Quiet at *;unfold grade;rw [z]
    have E := forceGain u q
    rw [show p=624 by omega] at u
    exact ⟨g,twoOrigins (division u) q⟩
  intro d k
  refine P.reduce (Nat.le_refl _) ?_
  rintro f ⟨g,c,e,w⟩
  refine ⟨g,?_⟩
  rcases k with rfl|rfl
  · rcases e with rfl|rfl
    · exact ⟨_,103,0,by decide,by decide,by rw [w _ (by decide),w _ (by decide)];decide,by decide,rfl⟩
    exact ⟨_,151,48,by decide,by decide,by rw [w _ (by decide),w _ (by decide)];decide,by decide,rfl⟩
  rcases e with rfl|rfl
  · exact ⟨_,51,52,by decide,by decide,by rw [w _ (by decide),w _ (by decide)];decide,by decide,rfl⟩
  exact ⟨_,47,48,by decide,by decide,by rw [w _ (by decide),w _ (by decide)];decide,by decide,rfl⟩

theorem improved (h : TightFit Q s) (fit : ExactFit Q s)
    (few : missing (fun f => Quiet f.m) s≤33) :
    Commonly Q s (4*Q-54) Division52 := by
  obtain ⟨r,a,e,H⟩ := wideCalibrate h
  have v : ExactFit Q (s.map (scaleTable r)) := by
    obtain ⟨dec,ok⟩ := fit
    refine ⟨fun y b => dec (a*y%(16*(Q:Int))) b,?_⟩
    intro x d b u
    obtain ⟨l,q,rfl⟩ := scaleBack u
    dsimp only;rw [undoWide e];exact ok _ _ _ q
  have p (t : List Row) :
      missing (fun f => Quiet f.m) (t.map (scaleTable r))≤missing (fun f => Quiet f.m) t := by
    induction t with
    | nil => simp
    | cons f t ih =>
      simp only [List.map_cons,missing]
      have E (q : Quiet f.m) : Quiet (scaleTable r f).m := by
        unfold Quiet at *;simp [scaleTable,q]
      by_cases k : Quiet f.m
      · rw [if_pos k,if_pos (E k)];omega
      rw [if_neg k];split <;> omega
  have z := reserves H v (Nat.le_trans (p s) few)
  obtain ⟨A,B,b,k⟩ := anchors H
  have U := mostly ⟨H,b,k⟩ v z
  have g : Large (s.map (scaleTable r)) (4*Q-54+1)
      (fun f => Graded Q f ∧ Division52 (grade Q f)) :=
    U.reduce (by have := H.big;omega) (fun _ y => y.full H)
  apply commonAxis _ H e g
  rintro q q' W ⟨c,L,V⟩
  exact ⟨c,L,fun i l => (W _ l).trans (V _ l)⟩

theorem aligned (h : TightFit Q s) (fit : ExactFit Q s)
    (few : missing (fun f => Quiet f.m) s≤33)
    (quiet : ∀ r a, missing (fun f => Quiet (projected Q r a f)) s≤33) :
    Commonly Q s (4*Q-87) Aligned52 := by
  obtain ⟨r,w,p,u,h⟩ := improved h fit few
  exact ⟨_,_,p,u,(commonPart h (quiet r w)).reduce (by omega) (fun _ k => twoOrigins k.1 k.2)⟩

#print axioms improved
end RegisterLimit.Readout.Cut

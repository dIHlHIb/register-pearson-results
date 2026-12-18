import LiftEight
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

def Exceptional (Q : Nat) (f : Row) := ∃ b n, n<8 ∧ Outlying Q n b f

theorem atMost (h : Calibrated Q s) (e : Large s 72 (fun f => ∃ n, n<8 ∧ Outlying Q n b f)) :
    False := by
  have cut : Large s 72 (fun f => Outlying Q 5 b f ∨
      ∃ n, n<8 ∧ (n≠5 ∧ Outlying Q n b f)) := by
    refine e.reduce (Nat.le_refl _) ?_
    rintro f ⟨n,l,r⟩
    by_cases v : n=5
    · subst n;exact .inl r
    exact .inr ⟨n,l,v,r⟩
  rcases cut.splitTwo (k:=16) (m:=57) (by decide) with u|u
  · exact noSixteen h u
  obtain ⟨n,_,t,w,l,a⟩ := chooseClass (A:=fun n f => n≠5 ∧ Outlying Q n b f)
    (m:=8) u (by decide)
  have ne : n≠5 := by
    cases t with
    | nil => contradiction
    | cons f t => exact (a f (by simp)).1
  exact ne (octet (n:=n) (b:=b) h w l (fun f m => (a f m).2)).1

theorem fewExceptions (h : Calibrated Q s) : ¬Large s 143 (Exceptional Q) := by
  intro e
  have c : Large s 143 (fun f => (∃ n, n<8 ∧ Outlying Q n false f) ∨
      ∃ n, n<8 ∧ Outlying Q n true f) := by
    refine e.reduce (Nat.le_refl _) ?_
    rintro f ⟨b,u⟩
    cases b
    · exact .inl u
    exact .inr u
  rcases c.splitTwo (k:=72) (m:=72) (by decide) with p|p <;> exact atMost h p

theorem goodRows (h : Calibrated Q s) :
    Large s (2*Q+3) (fun f => Thin f ∧ ¬Exceptional Q f) := by
  have v := h.limit (Within.refl s)
  have := h.big
  have := h.size
  have m : Large s (4*Q-45) Thin := Large.obtainMany (by omega)
  have j : Large s (4*Q-45) (fun f => Exceptional Q f ∨ Thin f ∧ ¬Exceptional Q f) := by
    refine m.reduce (Nat.le_refl _) ?_
    intro f e;by_cases p : Exceptional Q f
    · exact .inl p
    exact .inr ⟨e,p⟩
  exact (j.splitTwo (k:=143) (by omega)).resolve_left (fewExceptions h)

#print axioms goodRows
end RegisterLimit.Readout

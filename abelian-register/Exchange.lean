import ProfileCompact
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {U P N : Int}

def Plays (f : Row) (U P N : Int) (b : Bool) :=
  Offer [f] 0 false 51 ∧ Offer [f] U b (51+P) ∧ Offer [f] (-U) b (51-N)

def Move (s : List Row) (U P N : Int) (b : Bool) (d : Int) :=
  Offer s (U*d) (wire b d) (51*(s.length:Int)+(if 0≤d then P*d else N*d))

theorem shortMoves (r : ∀ f∈s, Plays f U P N b) (l : -(s.length:Int)≤d)
    (u : d≤s.length) : Move s U P N b d := by
  induction s generalizing d with
  | nil =>
    have : d=0 := by simp at *;omega
    subst d
    exact ⟨_,by simpa [wire] using Delta.nil,by simp⟩
  | cons f s ih =>
    obtain ⟨z,h,k⟩ := r f (List.mem_cons_self ..)
    have R (d : Int) := @ih d (fun g m => r _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons] at l u
    unfold Move at *
    rw [List.length_cons]
    by_cases a : d>0
    · have B := h.add (R (d-1) (by omega) (by omega))
      rw [Int.mul_sub,Int.mul_one,show U+(U*d-U)=U*d by omega,
          show xor b (wire b (d-1))=wire b d by
            have := wireAdd b 1 (d-1)
            rw [show 1+(d-1)=d by omega,show wire b 1=b by simp [wire]] at this
            exact this.symm] at B
      apply B.down
      rw [if_pos (show 0≤d by omega),if_pos (show 0≤d-1 by omega),Int.mul_sub,Int.mul_one]
      omega
    by_cases w : d<0
    · have B := k.add (R (d+1) (by omega) (by omega))
      rw [Int.mul_add,Int.mul_one,show -U+(U*d+U)=U*d by omega] at B
      have J : xor b (wire b (d+1))=wire b d := by
        have := wireAdd b (-1) (d+1)
        rw [show -1+(d+1)=d by omega,show wire b (-1)=b by simp [wire]] at this
        exact this.symm
      rw [J] at B
      apply B.down
      rw [if_neg (show ¬0≤d by omega)]
      by_cases q : d= -1
      · subst d;simp;omega
      rw [if_neg (show ¬0≤d+1 by omega),Int.mul_add,Int.mul_one];omega
    have : d=0 := by omega
    subst d
    have B := z.add (R 0 (by omega) (by omega))
    rw [Int.zero_add,Bool.false_xor] at B
    apply B.down;omega

theorem longMoves (h : Extras n t) (d : Nat) (l : d≤n) :
    Offer t (8*(d:Int)) false (51*(t.length:Int)+408*d) := by
  induction h generalizing d with
  | nil =>
    have : d=0 := by omega
    subst d;exact ⟨_,by simpa using Delta.nil,by simp⟩
  | @cons n s f g p _ ih =>
    cases d with
    | zero =>
      have H := p.2.2.1.add (ih 0 (by omega))
      rw [Int.zero_add] at H
      apply H.down;simp only [List.length_cons];omega
    | succ d =>
      have H := p.2.2.2.add (ih d (by omega))
      rw [show (8:Int)+8*d=8*(↑(d+1):Int) by omega] at H
      apply H.down;simp only [List.length_cons];omega

def Stock (Q : Nat) (s : List Row) (U P N : Int) (b : Bool) :=
  ∀ d, -7≤d → U*d≤8*(Q:Int) → Move s U P N b d

theorem makeStock (h : Extras Q t) (r : ∀ f∈s, Plays f U P N b) (k : 7≤s.length)
    (a : (U=1 ∧ (P=50 ∨ P=51)) ∨ (U=2 ∧ P=102)) : Stock Q (t++s) U P N b := by
  intro d l u
  obtain ⟨j,v,e,w,W⟩ : ∃ j : Nat, j≤Q ∧ ∃ e : Int, -7≤e ∧ e≤7 ∧
      8*j+U*e=U*d ∧ e%2=d%2 ∧
      (if 0≤d then P*d else N*d)≤408*j+(if 0≤e then P*e else N*e) := by
    by_cases m : d<0
    · exact ⟨0,Nat.zero_le _,d,l,by omega,by simp⟩
    rcases a with ⟨rfl,h⟩|⟨rfl,rfl⟩
    · refine ⟨(d/8).toNat,by omega,d%8,by omega,by omega,by omega,by omega,?_⟩
      rcases h with rfl|rfl <;> split <;> split <;> omega
    refine ⟨(d/4).toNat,by omega,d%4,by omega,by omega,by omega,by omega,?_⟩
    split <;> split <;> omega
  obtain ⟨q,L,E,H⟩ := W
  have R := (longMoves h j v).add (shortMoves (d:=e) r (by omega) (by omega))
  rw [L,Bool.false_xor,show wire b e=wire b d by unfold wire;rw [E]] at R
  apply R.down;rw [List.length_append];omega

#print axioms makeStock
end RegisterLimit.Readout.Cut

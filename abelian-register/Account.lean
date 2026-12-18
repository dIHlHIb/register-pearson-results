import Cheap
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

def Account (Q : Nat) (b : Bool) (s : List Row) (C : Int) (h w : Nat) :=
  Remote Q b s C ∨ ∃ a : Nat, a≤3 ∧
    (a=3 ∨ (C≤a ∧ (C=a → w=2*h ∧ h≤a ∧ s.length=h))) ∧
    Cheap Q b s a (51*(s.length:Int)-12*C+8*a)

theorem accountHigh (big : 64≤Q) (e : Few f n) (l : 6≤n) (u : n≤8) (b : Bool) :
    Remote Q b [f] ((n:Int)-5) ∨ Cheap Q b [f] 1 (51-4*((n:Int)-5)) := by
  by_cases g : n=6
  · subst n;exact cheapSix big e b
  rcases cheapMany big e (by omega) u b with x|x
  · exact .inl x
  exact .inr (x.down (by decide) (by omega))

theorem Rated.account (big : 64≤Q) (k : Rated s C h w) (p : w≤20) (b : Bool) :
    Account Q b s C h w := by
  induction k with
  | nil =>
    have z : Offer [] 0 false 0 := ⟨_,.nil,by decide⟩
    exact .inr ⟨0,by decide,.inr ⟨by decide,fun _ => ⟨rfl,by decide,rfl⟩⟩,z.cheap⟩
  | @cons f s n C h w e u k ih =>
    rcases ih (by omega) with ⟨z,L,R,G⟩|⟨a,l,r,g⟩
    · have B := (u.creditPair.claim).add G
      rw [Int.zero_add] at B
      exact .inl ⟨_,L,R,B.down (by rw [List.length_cons];omega)⟩
    have f0 : 51-12*((n:Int)-5)≤51-11*((n:Int)-5)+credit n := by
      unfold credit;repeat' first | omega | split
    have A := (u.creditPair.down f0).cheap.add g
    by_cases q : a=3
    · refine .inr ⟨3,by decide,.inl rfl,A.down (by omega) ?_⟩
      rw [List.length_cons];omega
    by_cases v : 6≤n
    · have N : n≤8 := by unfold credit at p;repeat' first | omega | split at p
      rcases accountHigh big u v N b with ⟨d,x,y,F⟩|B
      · have J := F.add (k.reserve.2.2.claim)
        rw [Int.add_zero] at J
        exact .inl ⟨_,x,y,J.down (by simp only [List.length_cons,List.length_nil];omega)⟩
      refine .inr ⟨min 3 (a+(n-5)),by omega,?_,(B.add g).down (by omega) ?_⟩
      · rw [List.length_cons]
        by_cases z : n=8
        · exact .inl (by omega)
        have : high n=1 ∧ credit n=2 := by
          unfold high credit;repeat' first | omega | split | constructor
        omega
      rw [List.length_cons];omega
    refine .inr ⟨a,l,.inr ⟨by omega,by intro;omega⟩,A.down (by omega) ?_⟩
    rw [List.length_cons];omega

#print axioms Rated.account
end RegisterLimit.Readout.Cut

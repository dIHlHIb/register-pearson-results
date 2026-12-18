import Clearing
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

theorem Rated.worth (big : 64≤Q) (k : Rated s C h w) (p : w=2*h) (b : Bool) :
    Remote Q b s C ∨ Nearby Q b s h (51*(s.length:Int)) := by
  induction k with
  | nil =>
    have z : Offer [] 0 false 0 := ⟨_,.nil,by decide⟩
    exact .inr ⟨0,by decide,by decide,z.claim⟩
  | @cons f s n C h w e u k ih =>
    have := k.creditFloor
    have a : 6≤n ∧ n≤7 ∧ high n=1 ∧ w=2*h := by
      unfold high credit at *
      repeat' first | omega | split at *
    rcases nearOrRemote big u a.1 a.2.1 b with ⟨d,l,r,F⟩|⟨d,l,r,F⟩
    · have G := F.add (k.reserve.2.2.claim)
      rw [Int.add_zero] at G
      exact .inl ⟨_,l,r,G.down (by simp only [List.length_cons,List.length_nil];omega)⟩
    rcases ih a.2.2.2 with ⟨z,L,R,G⟩|⟨z,L,R,G⟩
    · have B := (u.creditPair.claim).add G
      rw [Int.zero_add] at B
      exact .inl ⟨_,L,R,B.down (by rw [List.length_cons];omega)⟩
    exact .inr ⟨_,by omega,by omega,(F.add G).down (by rw [List.length_cons];omega)⟩

theorem longOrShort (big : 64≤Q) (r : Rated s C h w) (l : C≤2)
    (p : w=2*h) (t : h≤2) (len : s.length=h) (b : Bool) :
    ∃ (j : Nat) (e : Int), j≤Q ∧ -11≤e ∧ e≤11 ∧
      Claim Q b s (8*j+e) 52 (51*(s.length:Int)+8*j) := by
  rcases r.worth big p b with ⟨d,x,y,z,M,F⟩|⟨d,x,y,a⟩
  · refine ⟨(d/8).toNat,d%8,by omega,by omega,by omega,?_⟩
    rw [show 8*↑(d/8).toNat+d%8=d by omega]
    exact ⟨_,M,F.down (by omega)⟩
  by_cases far : d=12
  · subst d
    obtain ⟨u,E,v,Z,K⟩ := a
    have := Z.bounds
    exact ⟨1,4,by omega,by decide,by decide,u,E,v,Z,by omega⟩
  refine ⟨0,d,by omega,by omega,by omega,?_⟩
  simpa using a

#print axioms longOrShort
end RegisterLimit.Readout.Cut

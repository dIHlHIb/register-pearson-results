import Account
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

theorem stockWeak (a : Large v 35 Sized) (V : ∀ f∈v,Few f 5) :
    ∃ c, Large v 18 (fun f => Plays f 1 50 52 c) := by
  have A : Large v 35 (fun f => Plays f 1 50 52 false ∨ Plays f 1 50 52 true) := by
    obtain ⟨r,e,k,T⟩ := a
    refine ⟨_,e,k,?_⟩
    intro f m
    have G : Good f := ⟨T _ m,V _ (e.sub m)⟩
    obtain ⟨b,z,y⟩ := G.cards.2.1
    have X : Plays f 1 50 52 b := ⟨G.cards.1.1,z,y⟩
    cases b
    · exact .inl X
    exact .inr X
  rcases A.splitTwo (k:=18) (m:=18) (by decide) with q|q
  · exact ⟨_,q⟩
  exact ⟨_,q⟩

theorem settleClaim (c : Claim Q b u d L (51*(u.length:Int)))
    (a : Offer s d (wire b d) (51*(s.length:Int)+L*d))
    (p : Offer t 0 false (51*(t.length:Int)))
    (r : Sharp (16*(Q:Int)) (u++(s++t))) : False := by
  obtain ⟨z,e,y,X,g⟩ := c
  obtain ⟨x,A,w⟩ := a.add p
  have Z := X.add A
  rw [Bool.xor_false,Bool.xor_self] at Z
  have W := r Z (by rw [show z+(d+0)=z-(-d) by omega];exact congrDiff.mp e)
  simp only [List.length_append] at W
  omega

theorem clearBill (big : 64≤Q) (R : Rated u C h w) (l : C≤2) (p : w≤20)
    (T : Sharp (16*(Q:Int)) (u++v)) (V : ∀ f∈v,Few f 5)
    {z : Nat} (m : Within t v) (H : Offer t 0 false (51*(t.length:Int)+z))
    (pool : Large v (2*Q+39+t.length) Sized) :
    w=2*h ∧ h≤2 ∧ u.length=h ∧ z≤6 := by
  obtain ⟨k,E⟩ := m
  have A : Large k (2*Q+39) Sized := pool.after E (by omega)
  obtain ⟨r,i,P,G,kg⟩ := extras (n:=Q) (A.reduce (by omega) (fun _ e => e))
  have V' (f : Row) (h : f∈i) := V _ (E.subset (List.mem_append.mpr
    (.inr (P.subset (List.mem_append.mpr (.inr h))))))
  obtain ⟨b,t₁,⟨o,S⟩,K,U⟩ := stockWeak (A.after P (by omega)) V'
  have B : ((r++t₁)++(t++o)).Perm v := by
    have C := (List.perm_append_comm (l₁:=r++t₁) (l₂:=t)).append_right o
    rw [List.append_assoc t,List.append_assoc (r++t₁),List.append_assoc r t₁ o] at C
    exact C.trans ((((S.append_left r).trans P).append_left t).trans E)
  have Y : Sharp (16*(Q:Int)) (u++((r++t₁)++(t++o))) := T.perm (B.append_left u)
  have N := H.add (neutral o (fun f h => V' _ (S.subset (List.mem_append.mpr (.inr h)))))
  rcases R.account big p b with ⟨d,i,j,F⟩|⟨n,_,info,d,x,l₁,l₂,s₁,s₂,F⟩
  · have Z := makeStock G U (by omega) (Or.inl ⟨rfl,Or.inl rfl⟩) d (by omega) (by omega)
    unfold Move at Z
    rw [Int.one_mul,if_pos (show 0≤d by omega)] at Z
    exact (settleClaim (F.down (y:=51*(u.length:Int)) (by omega)) Z
      (N.down (by rw [List.length_append];omega)) Y).elim
  have Z := shortMoves (d:=d) U (by omega) (by omega)
  unfold Move at Z
  rw [Int.one_mul] at Z
  have D := (longMoves G 0 (by omega)).add Z
  simp only [Int.ofNat_zero,Int.mul_zero,Int.zero_add,Bool.false_xor] at D
  obtain ⟨a,k,y,Q',P'⟩ := F
  obtain ⟨_,L,X⟩ := D.add N
  have O := Q'.add L
  simp only [Bool.xor_false,Bool.xor_self] at O
  have W := Y O (by rw [show a+(d+(0+0))=a-(-d) by omega];exact congrDiff.mp k)
  simp only [List.length_append] at W
  split at X <;> omega

#print axioms clearBill
end RegisterLimit.Readout.Cut

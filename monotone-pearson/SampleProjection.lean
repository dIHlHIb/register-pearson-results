import BitDependence
import IntersectionSignal
/-! Sample values of the two signals are projections. The address
of the input bit is fixed before any Boolean input is seen. -/
namespace Placed
variable {m d : Nat}

def ReadsOne (F : Rows m d → Int) :=
  ∃ i : Fin m, ∃ j : Nat, ∀ A B : Rows m d, (A.bits i)[j]?=(B.bits i)[j]? → F A=F B

private theorem lookupRow (mp : 0<m) (s : Bool) (n : Nat) (O : Fin m → Nat)
    (apartRows : ∀ i j, i≠j → apart (10*d) (O i) (O j)) :
    ReadsOne (fun A : Rows m d => mix (List.finRange m)
      (fun i => row (O i) m (10*d) ((expand s A).bits i) s) n) := by
  let start := fun i => O i+4*span m (10*d)
  let inData := fun i => start i≤n ∧ n<start i+80*d
  have uniq (i j : Fin m) (hi : inData i) (hj : inData j) : i=j := by
    by_cases eq : i=j
    · exact eq
    have dis := apartRows i j eq
    unfold apart radius at dis
    unfold inData start at hi hj
    omega
  have pick : ∃ i, ∀ j, inData j → j=i := by
    by_cases found : ∃ j, inData j
    · obtain ⟨i,h⟩ := found
      exact ⟨i,fun j q => uniq j i q h⟩
    · exact ⟨⟨0,mp⟩,fun j q => False.elim (found ⟨j,q⟩)⟩
  obtain ⟨i,p⟩ := pick
  refine ⟨i,(n-start i)/80,?_⟩
  intro A B eq
  unfold mix
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have localEq (u : Nat) (hu : u=n-start j) (hj : start j≤n) :
      PacketOverlap.wave ((expand s A).bits j) u=PacketOverlap.wave ((expand s B).bits j) u := by
    by_cases inside : inData j
    · have q := p j inside
      subst j
      rw [hu]
      exact localDependency s _ _ _ ((A.len i).trans (B.len i).symm) eq
    · unfold inData at inside
      have outside : 8*(10*d)≤u := by omega
      rw [PacketOverlap.outside _ _ (by rw [(expand s A).len]; exact outside),
        PacketOverlap.outside _ _ (by rw [(expand s B).len]; exact outside)]
  unfold row plus
  apply congrArg (fun x => put (O j) (TentPacket.packet (16*(10*d))) n+x)
  change put (start j) _ n=put (start j) _ n
  simp only [put,TentLoss.shift]
  split
  · rfl
  · have v := localEq _ rfl (by omega)
    split <;> simp only [neg,v]

theorem textLiteral (m d : Nat) (mp : 0<m) (i : Nat) :
    ReadsOne (fun A : Rows m d => text (expand false A) i) := by
  obtain ⟨a,j,h⟩ := lookupRow (d:=d) mp false i (fun a => left m (10*d) 0 a)
    (fun a b ne => redApart _ _ a b (Nat.zero_le _) ne)
  refine ⟨a,j,?_⟩
  intro A B same
  have v : topWave (expand false A) 0 i=topWave (expand false B) 0 i := h A B same
  simp only [text,ext,show (i:Int).toNat=i by omega,v]

theorem patternLiteral (m d : Nat) (hs : List Nat) (mp : 0<m) (i : Nat) :
    ReadsOne (fun B : Rows m d => pattern (expand true B) hs i) := by
  obtain ⟨a,j,h⟩ := lookupRow (d:=d) mp true i (fun a => right m (10*d) a)
    (fun a b ne => blueApart _ a b ne)
  refine ⟨a,j,?_⟩
  intro A B same
  have v : bottomWave (expand true A) i=bottomWave (expand true B) i := h A B same
  simp only [pattern,ext,whole,plus,show (i:Int).toNat=i by omega,v]

#print axioms textLiteral
#print axioms patternLiteral
end Placed

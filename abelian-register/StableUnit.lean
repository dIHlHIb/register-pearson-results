import StableGrid
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem Offset.zeroStep (h : Calibrated Q s) (p : Within t s) (len : t.length≤16)
    (low : Offset t x false) (step : (2*(Q:Int)) ∣ x) : (16*(Q:Int)) ∣ x := by
  obtain ⟨a,b,d,z,j,k,X,Y,r,m⟩ := low
  have eq : j=k := by revert m;cases j <;> cases k <;> decide
  subst k
  exact Same.zeroStep h p len (a:=a-b) ⟨_,_,_,_,_,X,Y,r.symm,Int.le_refl _⟩ step

theorem Graded.unit (a : Graded Q f) (h : Calibrated Q s) :
    ∃ x b, Offset [f] x b ∧ x%(2*(Q:Int))=1 := by
  have l : grade Q f 0=0 := by
    have := h.big
    unfold grade
    rw [Int.sub_self,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega),Int.sub_self]
  have g : ∃ i : Nat, i≤255 ∧ grade Q f i=1 := by
    have X := a.bounds h.big (i:=52) (by decide)
    have Y := a.bounds h.big (i:=104) (by decide)
    have Z := a.bounds h.big (i:=156) (by decide)
    have := a.2
    have N (i j : Nat) (e : i≤255) (t : j+52≤i) : grade Q f i≠grade Q f j := by
      intro b;have := a.same h e (by omega) b;omega
    have A := N 52 0 (by decide) (by decide)
    have B := N 104 0 (by decide) (by decide)
    have C := N 156 0 (by decide) (by decide)
    have D := N 255 52 (by decide) (by decide)
    have E := N 255 104 (by decide) (by decide)
    have F := N 255 156 (by decide) (by decide)
    have J := N 104 52 (by decide) (by decide)
    have K := N 156 52 (by decide) (by decide)
    have L := N 156 104 (by decide) (by decide)
    by_cases y : grade Q f 52=1
    · exact ⟨52,by decide,y⟩
    by_cases z : grade Q f 104=1
    · exact ⟨104,by decide,z⟩
    exact ⟨156,by decide,by omega⟩
  obtain ⟨i,k,v⟩ := g
  exact ⟨_,_,Offset.single (j:=0) f k (by decide),
    by rw [(a.1.arc h.big k).1,v];exact Int.emod_eq_of_lt (by decide) (by have := h.big;omega)⟩

def Anchor (Q : Nat) (a : Int) (b : Bool) (f : Row) :=
  ∃ x, Offset [f] x b ∧ x%(16*(Q:Int))=a%(16*(Q:Int))

theorem anchors (h : Calibrated Q s) :
    ∃ a b, a%(2*(Q:Int))=1 ∧ Large s 10 (Anchor Q a b) := by
  let P (b : Bool) (f : Row) := ∃ x, Offset [f] x b ∧ x%(2*(Q:Int))=1
  have v : Large s 21 (fun f => P false f ∨ P true f) := by
    refine (forwardRows h).reduce (by have := h.big;omega) ?_
    intro f m
    obtain ⟨x,b,q,e⟩ := m.unit h
    cases b
    · exact .inl ⟨_,q,e⟩
    exact .inr ⟨_,q,e⟩
  have y : ∃ b, Large s 11 (P b) := by
    rcases v.splitTwo (k:=11) (m:=11) (by decide) with u|u <;> exact ⟨_,u⟩
  obtain ⟨b,t,p,l,u⟩ := y
  cases t with
  | nil => contradiction
  | cons f t =>
    obtain ⟨a,v,e⟩ := u f (by simp)
    refine ⟨a,b,e,t,p.pop,by rw [List.length_cons] at l;omega,?_⟩
    intro g m
    obtain ⟨x,r,w⟩ := u g (by simp [m])
    have z : Offset [f,g] (a-x) false := by simpa [Int.sub_eq_add_neg] using v.add r.rev
    exact ⟨x,r,(congrDiff.mpr (Offset.zeroStep h (p.pair m) (by simp) z
      (congrDiff.mp (e.trans w.symm)))).symm⟩

#print axioms anchors
end RegisterLimit.Readout

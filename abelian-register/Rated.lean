import UniformLabels
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

/-- Excess above a line of slope −11 through (5,51). -/
def credit (r : Nat) : Nat :=
  if r≤5 then 5-r else if r≤7 then 2 else if r=8 then 13 else 21

def high (r : Nat) : Nat := if r=8 then 2 else if 6≤r then 1 else 0

theorem credited {r : Nat} (f : Nat → Nat) (a : ∀ i, i≤255 → f i<r) :
    ∃ i j, i≤255 ∧ j≤255 ∧ f i=f j ∧ 106+credit r+j≤i+11*r := by
  let d := 106+credit r-11*r
  by_cases h : 12≤r
  · exact ⟨0,0,by decide,by decide,rfl,by unfold credit;repeat' first | omega | split⟩
  have b : r*d≤255 ∧ 1≤d := by
    exact (show ∀ n : Fin 12, let d := 106+credit n.val-11*n.val
      n.val*d≤255 ∧ 1≤d by decide) ⟨r,by omega⟩
  have l (i : Nat) (u : i<r+1) : i*d≤255 := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) b.1
  apply Classical.byContradiction;intro no
  have k (i j : Nat) (u : i<r+1) (v : j<r+1) (e : f (i*d)=f (j*d)) : i≤j := by
    apply Nat.le_of_not_gt;intro g
    have := Nat.mul_le_mul_right d (show j+1≤i by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    apply no;exact ⟨_,_,l i u,l j v,e,by unfold d at *;omega⟩
  have := lineCount (m:=r+1) (fun i => f (i*d)) (fun i u => a _ (l i u))
    (fun i j u v e => Nat.le_antisymm (k _ _ u v e) (k _ _ v u e.symm))
  omega

theorem Few.creditPair (r : Few f n) :
    Offer [f] 0 false (51-11*((n:Int)-5)+credit n) := by
  obtain ⟨l,p,q⟩ := r
  obtain ⟨i,j,a,c,e,k⟩ := credited l p
  obtain ⟨d,b⟩ := q i j a c e
  have v := Delta.one f a c
  rw [d,b,Int.sub_self,Bool.xor_self] at v
  exact ⟨_,v,by omega⟩

inductive Rated : List Row → Int → Nat → Nat → Prop
  | nil : Rated [] 0 0 0
  | cons {f s n C h w} (e : n≠5) (r : Few f n) (p : Rated s C h w) :
    Rated (f::s) (C+((n:Int)-5)) (h+high n) (w+credit n)

theorem Rated.reserve (r : Rated s C h w) :
    s.length≤w ∧ 3*(h:Int)≤C+w ∧ Offer s 0 false (51*(s.length:Int)-11*C+w) := by
  induction r with
  | nil => exact ⟨by decide,by decide,_,.nil,by decide⟩
  | @cons f s n C h w e r _ ih =>
    obtain ⟨a,p,q⟩ := ih
    have F : 1≤credit n ∧ 3*(high n:Int)≤(n:Int)-5+credit n := by
      unfold credit high
      repeat' first | omega | split
    rw [List.length_cons]
    exact ⟨by omega,by omega,(r.creditPair.add q).down (by omega)⟩

theorem Rated.trace {F : Row → Row} (p : Rated s C h w) (t : ∀ f, Traces f (F f)) :
    Rated (s.map F) C h w := by
  induction p with
  | nil => exact .nil
  | cons e r _ ih => exact .cons e (r.trace (t _)) ih

theorem Rated.creditFloor (r : Rated s C h w) : 2*h≤w := by
  induction r with
  | nil => decide
  | @cons f s n C h w e r _ ih =>
    have : 2*high n≤credit n := by unfold high credit;repeat' first | omega | split
    omega

#print axioms Rated.reserve
end RegisterLimit.Readout.Cut

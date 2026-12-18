import MixRegular
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


namespace Exact
noncomputable abbrev stripped (t : List Row) := (t.map blank).map halve

theorem trivialBit (v : f∈stripped t) : ¬Active f := by
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp v
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
  rintro ⟨i,_,e⟩
  exact e rfl

theorem Upper.top (a : Upper s) (h : Mixed s) : Both s 543 30000 := by
  obtain ⟨t,u,rfl,n,l,_,o,_⟩ := h
  obtain ⟨f,m,w⟩ := a
  obtain ⟨r,k⟩ := Within.pick m
  have z := k.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at z
  have q (g) (b : g∈r) : Ordered g := o _ (k.mem_iff.mp (by simp [b]))
  rcases w with w|w
  · obtain ⟨b,v⟩ := topFill q (d:=1) (by decide) (by omega)
    have e := (w.add v).perm k
    rw [show 4+(4*(r.length:Int)-1)=543 by omega] at e
    exact fun _ => (e _).down (by omega)
  obtain ⟨b,v⟩ := topFill q (d:=0) (by decide) (by omega)
  have e := (w.add v).perm k
  rw [show 3+(4*(r.length:Int)-0)=543 by omega] at e
  exact fun _ => (e _).down (by omega)

theorem Raised.cover (a : Raised s) (h : Mixed s) :
    ∃ j : Int, (j=0 ∨ j=1) ∧ ∀ d : Int, -481≤d → d≤481 →
      Both s (-d) (51*136-1+51*j+credit (-d-j)) := by
  obtain ⟨u,⟨v,p⟩,l,y⟩ := a
  obtain ⟨t,r,rfl,n,w,_,o,_⟩ := h
  have b := p.length_eq
  rw [List.length_append,List.length_append] at b
  have m := stackBlank (s:=v) (fun f e => o f (p.mem_iff.mp (List.mem_append.mpr (.inr e))))
  have k : ∃ j : Int, (j=0 ∨ j=1) ∧ Both u j (51*(u.length:Int)-1+51*j) := by
    rcases y with z|z
    · exact ⟨0,.inl rfl,fun c => (z c).down (by omega)⟩
    exact ⟨1,.inr rfl,fun c => (z c).down (by omega)⟩
  obtain ⟨j,J,H⟩ := k
  refine ⟨j,J,?_⟩
  intro d g G
  obtain ⟨c,q⟩ := (m.creditBid (d:=-d-j) (by rw [List.length_map];omega) (by omega)
    (by omega)).unblanked
  have B := (H.add q).perm p
  rw [show j+(-d-j)= -d by omega,List.length_map] at B
  exact fun c => (B c).down (by omega)

theorem mixedCap (h : Better (s++t)) (w : Mixed s) : Cap (stripped t) 481 := by
  intro x y z a b c l r
  have e := l.fixed r (fun _ j => trivialBit j)
  subst c;exact (StackLift.lifted (w.rule h) _ _ _ _ _ l r).1

theorem observe (h : Better (s++t)) (w : Mixed s) {e : Int}
    (l : Run (stripped t) x z b) (r : Run (stripped t) y d c)
    (v : Both s (-(z-d)) e) : e+(x-y)≤13053 := by
  have q := l.fixed r (fun _ j => trivialBit j)
  obtain ⟨m,_⟩ := StackLift.carry _ (Nat.le_refl _) (w.rule h) l r q
  obtain ⟨a,p⟩ := m.bid.unblanked
  exact clash h (v a) p (by omega)

theorem Upper.cap (a : Upper s) (h : Better (s++t)) (w : Mixed s) :
    Cap (stripped t) 480 := by
  intro x y z d b c l r
  have q := l.fixed r (fun _ j => trivialBit j)
  obtain ⟨m,_,u,_,v⟩ := StackLift.carry _ (Nat.le_refl _) (w.rule h) l r q
  by_cases e : z-d=481
  · obtain ⟨i,j⟩ := m.bid.unblanked
    have := clash h (a.top w i) j (by omega)
    rw [e,show credit 481=18113 by decide] at v;omega
  omega

theorem noUpper (a : Upper s) (h : Better (s++t)) (w : Mixed s) (n : t.length=120) : False := by
  obtain ⟨x,y,z,d,b,c,l,r,o,_,k⟩ := bill 0 (a.cap h w)
  have j := l.fixed r (fun _ v => trivialBit v);subst c
  have v := (StackLift.lifted (w.rule h) _ _ _ _ _ l r).2
  have e : (stripped t).length=120 := by simp [stripped,n]
  rw [e] at o k
  exact (Int.not_lt.mpr v) (wins (by omega) (by omega))
end Exact


#print axioms Exact.noUpper
end RegisterLimit.Readout

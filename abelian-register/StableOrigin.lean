import StableFlag
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def OnAxis (Q : Nat) (a : Int) (b : Bool) (w : Int) (f : Row) :=
  ∀ i, i≤255 → (16*(Q:Int)) ∣ offBy Q a f i-(if markBit b f i Q then w else 0)

variable {P : Row → Prop}

theorem Ruler.axis (r : Ruler Q a b s) (v : Large s (n+1) P)
    (cut : ∀ f, P f → Graded Q f) :
    ∃ w : Int, (16*(Q:Int)) ∣ w+w ∧ Large s n (fun f => P f ∧ OnAxis Q a b w f) := by
  classical
  obtain ⟨t,p,l,u⟩ := v
  by_cases c : ∃ f∈t, ∃ i, i≤255 ∧ markBit b f i Q=true
  · obtain ⟨f,m,i,k,h⟩ := c
    let v := t.erase f
    have z := (List.perm_cons_erase m).symm
    have H : Within (f::v) s := Within.trans (t:=t) ⟨[],by simpa [v] using z⟩ p
    have len : v.length=n := by have e := z.length_eq;rw [List.length_cons] at e;unfold v;omega
    have K (g) (j : g∈v) := u g (z.mem_iff.mp (List.mem_cons_of_mem _ j))
    let T := offBy Q a f i
    have pair (g) (e : g∈v) (j) (d : j≤255) (q : markBit b g j Q=true) :=
      r.marked (H.pair e) (cut _ (u _ m)) (cut _ (K g e)) k d h q
    let w := if (16*(Q:Int)) ∣ T+T then T else 0
    refine ⟨w,by unfold w;split;assumption;simp,
      v,H.pop,len,?_⟩
    intro g e
    refine ⟨K g e,?_⟩
    intro j d
    split
    · rename_i q
      obtain ⟨x,y⟩ := pair g e j d q
      have E : (16*(Q:Int)) ∣ T+T := by
        have := Int.dvd_add x y
        rw [show offBy Q a f i-offBy Q a g j+(offBy Q a f i+offBy Q a g j)=T+T by unfold T;omega] at this
        exact this
      rw [show w=T by simp [w,E]]
      exact congrDiff.mp (congrDiff.mpr x).symm
    rename_i q
    rw [Int.sub_zero]
    exact r.unmarked ((Within.pick e).trans H.pop) (cut _ (K g e)) d (Bool.eq_false_iff.mpr q)
  refine ⟨0,by simp,?_⟩
  obtain ⟨j,o,e,q⟩ := p.select (n:=n) (by omega)
  refine ⟨j,o,e,?_⟩
  intro g m
  have b := q g m
  refine ⟨u _ b,?_⟩
  intro i l
  have y := r.unmarked ((Within.pick b).trans p) (cut _ (u _ b)) l
    (Bool.eq_false_iff.mpr (fun w => c ⟨g,b,i,l,w⟩))
  simpa using y

#print axioms Ruler.axis
end RegisterLimit.Readout

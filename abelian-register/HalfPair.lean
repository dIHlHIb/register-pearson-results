import HalfMove
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

def center (d : Int) := (d+256)%512-256
noncomputable def rep (f : Row) (b : Bool) : Nat := by
  classical
  exact if h : ∃ i, i≤255 ∧ f.bit i=b then Classical.choose h else 0
noncomputable def halve (f : Row) : Row :=
  ⟨fun i => let r := rep f (f.bit i)
            center (f.m i-f.m r)+center (f.m r-f.m 0), f.bit⟩

theorem anchorRep (f : Row) (h : i≤255) : rep f (f.bit i)≤255 ∧
    f.bit (rep f (f.bit i))=f.bit i := by
  have u : ∃ k, k≤255 ∧ f.bit k=f.bit i := ⟨i,h,rfl⟩
  unfold rep;rw [dif_pos u];exact Classical.choose_spec u

theorem singles (p : Safe [f]) (h : i≤255) (l : j≤255) (e : f.bit i=f.bit j) :
    Close (f.m i-f.m j) := by
  have q := Run.cons (f:=f) i h .nil
  rw [e] at q
  have m : Move [f] ((i:Int)-j) (f.m i-f.m j) :=
    ⟨_,_,_,_,_,0,q,.cons j l .nil,by omega,by omega⟩
  exact near p m (by omega) (by omega)

theorem toCenter (h : Close d) : -137≤center d ∧ center d≤137 := by
  unfold Close at h;unfold center;omega

theorem sameLift (p : Safe [f]) (h : i≤255) (l : j≤255) (e : f.bit i=f.bit j) :
    (halve f).m i-(halve f).m j=(f.m i-f.m j+512)%1024-512 := by
  obtain ⟨a,u⟩ := anchorRep f l
  have r := toCenter (singles p h a (e.trans u.symm))
  have s := toCenter (singles p l a u.symm)
  have v := singles p h l e
  simp only [halve,e]
  unfold Close at v;unfold center at *;omega

theorem bothSigns (h : Close (d+v)) (k : Close (d-v)) :
    -137≤center d ∧ center d≤137 := by
  unfold Close at *;unfold center;omega

theorem AsPair.symm (p : AsPair f g) : AsPair g f := by
  intro a b i j ha hb hi hj u v
  rw [Int.add_comm];exact p i j a b hi hj ha hb v u

theorem everyCenter (p : Safe [f]) (q : AsPair f g)
    (ha : a≤255) (hk : k≤255) (alt : g.bit a≠g.bit k)
    (hi : i≤255) (hj : j≤255) : -137≤center (f.m i-f.m j) ∧ center (f.m i-f.m j)≤137 := by
  by_cases e : f.bit i=f.bit j
  · exact toCenter (singles p hi hj e)
  apply bothSigns (q _ _ _ _ hi hj ha hk e alt)
  rw [show f.m i-f.m j-(g.m a-g.m k)=f.m i-f.m j+(g.m k-g.m a) by omega]
  exact q _ _ _ _ hi hj hk ha e (Ne.symm alt)

theorem boundsLift (p : Safe [f]) (q : AsPair f g)
    (ha : a≤255) (hk : k≤255) (alt : g.bit a≠g.bit k)
    (hi : i≤255) (hj : j≤255) :
    (halve f).m i-(halve f).m j=center (f.m i-f.m j) ∧
      -137≤center (f.m i-f.m j) ∧ center (f.m i-f.m j)≤137 := by
  have m := fun {i j} (hi : i≤255) (hj : j≤255) => everyCenter p q ha hk alt hi hj
  have one (l) (h : l≤255) : (halve f).m l=center (f.m l-f.m 0) := by
    have r := (anchorRep f h).1
    have := m h r
    have := m r (j:=0) (by decide)
    have := m h (j:=0) (by decide)
    simp only [halve];unfold center at *;omega
  refine ⟨?_,m hi hj⟩
  have := m hi hj
  have := m hi (j:=0) (by decide)
  have := m hj (j:=0) (by decide)
  rw [one i hi,one j hj];unfold center at *;omega
#print axioms sameLift
#print axioms boundsLift
end RegisterLimit.Readout

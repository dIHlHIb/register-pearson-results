import CutSetup
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Traces (f g : Row) :=
  ∀ i j, i≤255 → j≤255 → f.m i=f.m j → f.bit i=f.bit j → g.m i=g.m j ∧ g.bit i=g.bit j

theorem Traces.trans {h : Row} (a : Traces f g) (b : Traces g h) : Traces f h := by
  intro i j l r u v
  obtain ⟨p,q⟩ := a i j l r u v
  exact b i j l r p q

theorem singleBound (p : Setup M s) (q : Delta s x d false)
    (l : -510≤x) (u : x≤510) : Near M (s.length+10) d := by
  obtain ⟨z,e,_,_,_,_,l1,l2⟩ := p.lift q
  have := l1 (by omega);have := l2 (by omega)
  exact ⟨z,e,by omega,by omega⟩

def Peers (s : List Row) :=
  ∀ f t, (f::t).Perm s → Active f → ∃ g∈t, Active g

theorem evenSmall (p : Setup M s) (e : f∈s)
    (l : i≤255) (u : j≤255) (a : f.bit i=f.bit j) : Near (M/2) (s.length+10) (f.m i-f.m j) := by
  have b := Delta.one f l u
  rw [a,Bool.xor_self] at b
  obtain ⟨z,w,k⟩ := singleBound p (b.pad (Within.pick e)) (by omega) (by omega)
  exact ⟨z,congrDown w ⟨2,by have := p.even;omega⟩,k⟩

theorem oddSmall (p : Setup M s) (e : f∈s) (r : Peers s)
    (l : i≤255) (u : j≤255) : Near (M/2) (s.length+10) (f.m i-f.m j) := by
  by_cases a : f.bit i=f.bit j
  · exact evenSmall p e l u a
  obtain ⟨t,k⟩ := Within.pick e
  have ac : Active f := by
    by_cases m : f.bit i=f.bit 0
    · exact ⟨j,u,by intro v;exact a (m.trans v.symm)⟩
    exact ⟨i,l,m⟩
  obtain ⟨g,v,z,o,c⟩ := r f t k ac
  have A := Delta.one f l u
  have B := Delta.one g o (j:=0) (by decide)
  rw [show xor (f.bit i) (f.bit j)=true by revert a;cases f.bit i <;> cases f.bit j <;> decide] at A
  rw [show xor (g.bit z) (g.bit 0)=true by revert c;cases g.bit z <;> cases g.bit 0 <;> decide] at B
  have L : Within [f,g] s := ((Within.pick v).cons f).trans ⟨[],by simpa using k⟩
  have R := (singleBound p ((A.add B).pad L) (by omega) (by omega)).add
    (singleBound p ((A.add B.flip).pad L) (by omega) (by omega))
  obtain ⟨d,h,m,n⟩ := R
  rw [show f.m i-f.m j+(g.m z-g.m 0)+(f.m i-f.m j+ -(g.m z-g.m 0))=2*(f.m i-f.m j) by omega] at h
  obtain ⟨t,H⟩ := congrDiff.mp h
  have even := p.even
  refine ⟨d/2,congrDiff.mpr ⟨t,?_⟩,by omega,by omega⟩
  have U := congrArg (fun x : Int => x*t) (show M=2*(M/2) by omega)
  dsimp at U
  rw [Int.mul_assoc] at U
  omega

def mid (R d : Int) := (d+R/2)%R-R/2

theorem midEq (p : Near M a d) (l : 2*a<M) :
    (mid M d)%M=d%M ∧ -a≤mid M d ∧ mid M d≤a := by
  obtain ⟨z,e,u,v⟩ := p
  unfold mid
  rw [congrPlus e (show (M/2)%M=(M/2)%M from rfl),
      show (z+M/2)%M=z+M/2 from Int.emod_eq_of_lt (by omega) (by omega),Int.add_sub_cancel]
  exact ⟨e.symm,u,v⟩

#print axioms oddSmall
end RegisterLimit.Readout.Cut

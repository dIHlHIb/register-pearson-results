import PairedPad
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}

variable {r l : Int}

theorem doubleInv (h : ∃ x t : Int, a*x=1+r*t) : ∃ x t : Int, a*x=1+(r*r)*t := by
  obtain ⟨x,t,v⟩ := h
  refine ⟨x*(1-r*t),-(t*t),?_⟩
  rw [←Int.mul_assoc,v,Int.add_mul,Int.one_mul,Int.mul_sub,Int.mul_one,
    Int.mul_neg,Int.mul_assoc r r,Int.mul_assoc r t,Int.mul_left_comm t r]
  omega

theorem oddInv (h : a%2=1) : ∃ r : Int, (a*r)%1024=1 := by
  have m : ∃ x t : Int, a*x=1+2*t := ⟨1,a/2,by omega⟩
  obtain ⟨x,t,v⟩ := doubleInv (doubleInv (doubleInv (doubleInv m)))
  change a*x=1+65536*t at v
  exact ⟨x,by omega⟩

def scaleTable (r : Int) (f : Row) : Row := ⟨fun i => r*f.m i,f.bit⟩

theorem scaleBack (p : Run (s.map (scaleTable r)) x d b) :
    ∃ a, Run s x a b ∧ d=r*a := by
  induction s generalizing x d b with
  | nil =>
    cases p;exact ⟨0,.nil,by simp⟩
  | cons f s ih =>
    rw [List.map_cons] at p
    cases p with
    | cons i u v =>
      obtain ⟨a,X,rfl⟩ := ih v
      exact ⟨_,.cons i u X,(Int.mul_add r (f.m i) a).symm⟩

theorem undoScale (h : (a*r)%1024=1) (x : Int) : a*(r*x%1024)%1024=x%1024 := by
  rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod,←Int.mul_assoc,
      Int.mul_emod (a*r),h,Int.one_mul,Int.emod_emod]

theorem Better.scale (h : Better s wide) (e : (a*r)%1024=1) :
    Better (s.map (scaleTable r)) wide := by
  obtain ⟨n,dec,ok⟩ := h
  refine ⟨by simpa using n,fun y b => dec (a*y%1024) b,?_⟩
  intro x d b p
  obtain ⟨l,q,rfl⟩ := scaleBack p
  dsimp only
  rw [undoScale e]
  exact ok _ _ _ q

theorem Same.scale (r : Int) (h : Same s d x) :
    Same (s.map (scaleTable r)) (r*d) x := by
  have up {u v : Int} {b : Bool} (p : Run s u v b) : Run (s.map (scaleTable r)) u (r*v) b := by
    clear h
    induction p with
    | nil => rw [Int.mul_zero];exact .nil
    | cons i k _ ih => rw [Int.mul_add];exact .cons i k ih
  obtain ⟨u,v,w,z,c,p,q,rfl,l⟩ := h
  exact ⟨_,_,_,_,_,up p,up q,Int.mul_sub _ _ _,l⟩

theorem InsideScale (r : Int) {i : Duo} (m : Present s i) (j : Duo)
    (a : j.left=scaleTable r i.left) (b : j.right=scaleTable r i.right) :
    Present (s.map (scaleTable r)) j := by
  obtain ⟨t,p⟩ := m
  refine ⟨t.map (scaleTable r),?_⟩
  rw [a,b]
  exact p.map _

theorem calibrate (h : Better s wide) : ∃ r : Int, Aligned (s.map (scaleTable r)) wide := by
  obtain ⟨p,n,_,w⟩ := supply h (Within.refl s) 1 (by have := h.size;omega)
  cases p with
  | nil => contradiction
  | cons i p =>
    have a : Present s i := Within.trans (s:=[i.left,i.right]) (t:=pack (i::p))
      ⟨pack p,List.Perm.refl _⟩ w
    obtain ⟨d,m,c⟩ := commonStep h
    have v := c i a
    let u := i.step/8
    have factor : i.step=8*u := by unfold u;omega
    obtain ⟨r,e⟩ := oddInv (a:=u) (by omega)
    have scaled := h.scale e
    let j : Duo := ⟨scaleTable r i.left,scaleTable r i.right,r*i.step,i.move.scale r,
      by rw [factor,Int.mul_left_comm];exact ⟨_,rfl⟩⟩
    have t := InsideScale r a j rfl rfl
    have q : j.step%1024=8 := by
      change (r*i.step)%1024=8
      rw [factor,Int.mul_left_comm,Int.mul_comm r u]
      omega
    exact ⟨r,scaled,fun l k => (universalStep scaled k t).trans q⟩

#print axioms calibrate
end RegisterLimit.Readout

import LocalUnit
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


variable {r q l : Int} {P Q : Row → Prop}

theorem Within.map (h : Within t s) (a : Row → Row) : Within (t.map a) (s.map a) := by
  obtain ⟨u,p⟩ := h
  exact ⟨u.map a,by rw [←List.map_append];exact p.map _⟩

theorem Large.map (h : Large s n P) (a : Row → Row) (v : ∀ f, P f → Q (a f)) :
    Large (s.map a) n Q := by
  obtain ⟨t,p,e,u⟩ := h
  refine ⟨_,p.map a,by simpa using e,?_⟩
  intro g m
  obtain ⟨f,l,rfl⟩ := List.mem_map.mp m
  exact v f (u f l)

theorem Aligned.transport (h : Aligned s wide) (a : Row → Row) (v : Better (s.map a) wide)
    (tr : ∀ t d, Same t d 510 → d%1024=8 →
      ∃ e, Same (t.map a) e 240 ∧ e%1024=8) : Aligned (s.map a) wide := by
  obtain ⟨p,n,f,w⟩ := supply h.toBetter (Within.refl s) 1 (by have := h.size;omega)
  cases p with
  | nil => contradiction
  | cons i p =>
    have u : Present s i := Within.trans (s:=[i.left,i.right]) (t:=pack (i::p))
      ⟨pack p,List.Perm.refl _⟩ w
    obtain ⟨e,q,o⟩ := tr _ _ (f i (by simp)) (h.law i u)
    let j : Duo := ⟨a i.left,a i.right,e,q,by omega⟩
    have m : Present (s.map a) j := u.map a
    exact ⟨v,fun k p => (universalStep v p m).trans o⟩

theorem congrMul (h : x%1024=y%1024) (r : Int) : (r*x)%1024=(r*y)%1024 := by
  rw [Int.mul_emod,h,←Int.mul_emod]

theorem Aligned.rescale (h : Aligned s wide) (e : r%128=1) :
    Aligned (s.map (scaleTable r)) wide := by
  obtain ⟨k,t⟩ := oddInv (a:=r) (by omega)
  rw [Int.mul_comm] at t
  apply h.transport _ (h.toBetter.scale t)
  intro l d p w
  obtain ⟨x,y,z,a,b,u,v,g,j⟩ := p.scale r
  refine ⟨r*d,⟨_,_,_,_,_,u,v,g,by omega⟩,?_⟩
  rw [congrMul (y:=8) (by omega : d%1024=8%1024) r];omega

def wire (b : Bool) (x : Int) := if x%2=1 then b else false

theorem wireAdd (b : Bool) (x y : Int) : wire b (x+y)=xor (wire b x) (wire b y) := by
  unfold wire;split <;> split <;> split <;> first | omega | simp

def shear (b : Bool) (f : Row) : Row := ⟨f.m,fun i => xor (f.bit i) (wire b (f.m i))⟩

theorem xorSwap (b c u v : Bool) : xor (xor b c) (xor u v)=xor (xor b u) (xor c v) := by
  cases b <;> cases c <;> cases u <;> cases v <;> rfl

theorem runShear (c : Bool) (p : Run s x d b) :
    Run (s.map (shear c)) x d (xor b (wire c d)) := by
  induction p with
  | nil => exact .nil
  | cons i l _ ih =>
    rw [wireAdd,xorSwap]
    exact .cons i l ih

theorem shearBack (c : Bool) (p : Run (s.map (shear c)) x d b) : Run s x d (xor b (wire c d)) := by
  have w : (shear c) ∘ (shear c)=id := by
    funext f;cases f;simp [Function.comp,shear]
  have := runShear c p
  rwa [List.map_map,w,List.map_id] at this

theorem Aligned.shear (h : Aligned s wide) (b : Bool) : Aligned (s.map (Readout.shear b)) wide := by
  have v : Better (s.map (Readout.shear b)) wide := by
    obtain ⟨dec,ok⟩ := h.fit
    refine ⟨by simpa using h.size,fun z u => dec z (xor u (wire b z)),?_⟩
    intro x d c p
    dsimp only
    rw [show wire b (d%1024)=wire b d by unfold wire;rw [show (d%1024)%2=d%2 by omega]]
    exact ok _ _ _ (shearBack b p)
  apply h.transport _ v
  rintro l d ⟨x,y,z,a,c,u,w,rfl,j⟩ m
  have k := runShear b u
  rw [show wire b z=wire b a by unfold wire;rw [show z%2=a%2 by omega]] at k
  exact ⟨_,⟨_,_,_,_,_,k,runShear b w,rfl,by omega⟩,m⟩

theorem reframe (h : Aligned s wide) : ∃ t q, Aligned t wide ∧ -5≤q ∧ q≤5 ∧ q%2=1 ∧
    Large t 11 (Atom q false) ∧ ∃ r b, t=(s.map (shear b)).map (scaleTable r) := by
  obtain ⟨d,b,q,o,l,u,e,m⟩ := shortAtom h
  obtain ⟨k,v⟩ := oddInv o
  let r := k*q
  have a : r%128=1 := by
    have y : (k*q)%128=(k*d)%128 := by rw [Int.mul_emod,e,←Int.mul_emod]
    unfold r;rw [y,Int.mul_comm];omega
  have t : (r*d)%1024=q%1024 := by
    unfold r;rw [Int.mul_comm,←Int.mul_assoc,Int.mul_emod,v,Int.one_mul,Int.emod_emod]
  refine ⟨_,q,(h.shear b).rescale a,l,u,by omega,?_,r,b,rfl⟩
  have p : Large (s.map (shear b)) 11 (Atom d false) := by
    apply m.map
    rintro f ⟨i,j,I,J,E,B⟩
    refine ⟨i,j,I,J,E,?_⟩
    change xor (xor _ _) (xor _ _)=false
    rw [xorSwap,B,←wireAdd,show wire b (f.m i+f.m j)=b by unfold wire;rw [if_pos (by omega)]]
    simp
  apply p.map
  rintro f ⟨i,j,I,J,E,B⟩
  refine ⟨i,j,I,J,?_,B⟩
  change (r*f.m i-r*f.m j)%1024=q%1024
  rw [←Int.mul_sub,congrMul E,t]


#print axioms reframe
end RegisterLimit.Readout

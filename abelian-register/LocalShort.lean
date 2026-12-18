import LocalFrame
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


variable {q : Int} {P : Row → Prop}

theorem Large.remove (h : Large (t++s) n P) (l : m+t.length≤n) : Large s m P := by
  induction t generalizing n with
  | nil =>
    rw [List.nil_append] at h;exact h.reduce (by omega) (fun _ p => p)
  | cons f t ih =>
    obtain ⟨u,p,e,w⟩ := h
    rw [List.cons_append] at p
    obtain ⟨r,o,v,k⟩ := p.dropHead
    apply ih (n:=r.length) ⟨r,o,rfl,fun _ m => w _ (v.sub m)⟩
    rw [List.length_cons] at l;omega

theorem Large.perm (h : Large s n P) (p : t.Perm s) : Large t n P := by
  obtain ⟨u,v,l,w⟩ := h
  exact ⟨u,v.trans ⟨[],by simpa using p.symm⟩,l,w⟩

theorem Large.neighbor (h : Large s n P) (p : Within t s) (l : m+t.length≤n) :
    ∃ u, Within (t++u) s ∧ u.length=m ∧ ∀ f∈u, P f := by
  obtain ⟨v,w⟩ := p
  obtain ⟨u,⟨z,a⟩,b,c⟩ := (h.perm w).remove l
  exact ⟨_,⟨z,by rw [List.append_assoc];exact (a.append_left _).trans w⟩,b,c⟩

structure Framed (s : List Row) (wide : Bool := false) : Prop extends Aligned s wide where
  basis : ∃ q, -5≤q ∧ q≤5 ∧ q%2=1 ∧ Large s 11 (Atom q false)

theorem Framed.correction (h : Framed s wide) (p : Within t s) (l : t.length≤7) (d : Int) :
    ∃ u a, Within (t++u) s ∧ u.length≤4 ∧ Delta u a false ∧ -20≤a ∧ a≤20 ∧ 8∣d+a := by
  obtain ⟨q,lq,uq,o,w⟩ := h.basis
  obtain ⟨k,v⟩ := oddInv o
  let i := ((-k*d+4)%8-4)
  have r : 8∣d+i*q := by
    have g : (i*q)%8=((-k*d)*q)%8 := by
      rw [Int.mul_emod,show i%8=(-k*d)%8 by unfold i;omega,←Int.mul_emod]
    rw [Int.neg_mul,Int.neg_mul,Int.mul_comm (k*d),←Int.mul_assoc] at g
    have y : (q*k*d)%8=d%8 := by
      rw [Int.mul_emod,show (q*k)%8=1 by omega,Int.one_mul,Int.emod_emod]
    omega
  have a : -4≤i ∧ i≤4 := by unfold i;omega
  have b : -20≤i*q ∧ i*q≤20 := by
    rcases show q= -5 ∨ q= -3 ∨ q= -1 ∨ q=1 ∨ q=3 ∨ q=5 by omega with
      y|y|y|y|y|y <;> subst q <;> omega
  by_cases e : 0≤i
  · obtain ⟨u,m,n,f⟩ := w.neighbor (m:=i.toNat) p (by omega)
    have g := repeatAtom f
    rw [show (u.length:Int)=i by omega,ite_self] at g
    exact ⟨_,_,m,by omega,g,b.1,b.2,r⟩
  obtain ⟨u,m,n,f⟩ := w.neighbor (m:=(-i).toNat) p (by omega)
  have g := (repeatAtom f).rev
  rw [show (u.length:Int)= -i by omega,ite_self,Int.neg_mul,Int.neg_neg] at g
  exact ⟨_,_,m,by omega,g,b.1,b.2,r⟩

theorem Framed.short (h : Framed s wide) (p : Within t s) (l : t.length≤2) (e : Delta t d false) :
    -54≤center10 d ∧ center10 d≤54 := by
  obtain ⟨u,a,w,n,k,b,c,r⟩ := h.correction p (by omega) d
  have y := Delta.small (e.add k) h.toAligned w (by rw [List.length_append];omega) r
  rw [List.length_append] at y
  unfold center10 at *;omega


#print axioms Framed.short
end RegisterLimit.Readout

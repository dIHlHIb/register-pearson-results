import WireStructure
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Delta (s : List Row) (x d : Int) (b : Bool) :=
  ∃ X Y Z W B C, Run s X Z B ∧ Run s Y W C ∧ X-Y=x ∧ Z-W=d ∧ xor B C=b

theorem Delta.one (f : Row) (p : i≤255) (q : j≤255) :
    Delta [f] ((i:Int)-j) (f.m i-f.m j) (xor (f.bit i) (f.bit j)) :=
  ⟨_,_,_,_,_,_,.cons i p .nil,.cons j q .nil,by simp,by simp,by simp⟩

theorem Delta.bounds (h : Delta s x d b) : -255*(s.length:Int)≤x ∧ x≤255*(s.length:Int) := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,_⟩ := h
  have := inputRange p;have := inputRange q;omega

theorem Delta.nil : Delta [] 0 0 false :=
  ⟨_,_,_,_,_,_,.nil,.nil,rfl,rfl,rfl⟩

theorem Delta.flip (h : Delta s x d b) : Delta s (-x) (-d) b := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,q,p,by omega,by omega,Bool.xor_comm ..⟩

theorem Delta.add (h : Delta s x d b) (l : Delta t y z c) :
    Delta (s++t) (x+y) (d+z) (xor b c) := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,r,u,rfl,rfl,rfl⟩ := l
  exact ⟨_,_,_,_,_,_,join p r,join q u,by omega,by omega,xorSwap ..⟩

theorem Delta.perm (h : Delta s x d b) (l : s.Perm t) : Delta t x d b := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,permInc l _ _ _ p,permInc l _ _ _ q,rfl,rfl,rfl⟩

theorem Delta.pad (h : Delta s x d b) (l : Within s t) : Delta t x d b := by
  obtain ⟨u,e⟩ := l
  obtain ⟨_,_,p⟩ := uniform u 0 (by decide)
  have z : Delta u 0 0 false := ⟨_,_,_,_,_,_,p,p,by omega,by omega,by simp⟩
  simpa using (h.add z).perm e

theorem Delta.cons (h : Delta (f::s) x d b) :
    ∃ (i j : Nat) (y z : Int) (c : Bool), i≤255 ∧ j≤255 ∧ Delta s y z c ∧
      x=(i:Int)-j+y ∧ d=f.m i-f.m j+z ∧ b=xor (xor (f.bit i) (f.bit j)) c := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := h
  cases p with
  | cons i hi p =>
    cases q with
    | cons j hj q =>
      exact ⟨i,j,_,_,_,hi,hj,⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩,by omega,by omega,xorSwap ..⟩

theorem Delta.zero (h : Delta [] x d b) : x=0 ∧ d=0 ∧ b=false := by
  obtain ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩ := h
  cases p;cases q;decide

def Sharp (M : Int) (s : List Row) :=
  ∀ {x d}, Delta s x d false → M ∣ d → x+2≤51*(s.length:Int)

theorem Sharp.perm (h : Sharp M s) (e : t.Perm s) : Sharp M t := by
  intro x d p k
  rw [e.length_eq]
  exact h (p.perm e) k

theorem Sharp.twist (h : Sharp M s) (a : 2 ∣ M) (b : Bool) :
    Sharp M (s.map (shear b)) := by
  rintro x d ⟨_,_,z,w,l,r,p,q,rfl,rfl,u⟩ k
  rw [List.length_map]
  refine h ⟨_,_,_,_,_,_,shearBack b p,shearBack b q,rfl,rfl,?_⟩ k
  rw [xorSwap,u]
  have E := congrDiff.mpr (Int.dvd_trans a k)
  simp [wire,E]

#print axioms Sharp.twist
end RegisterLimit.Readout.Cut

import CutTrace
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem Delta.original {F : Row → Row} (k : ∀ f, (F f).bit=f.bit) (h : Delta (t.map F) x d b) :
    ∃ z, Delta t x z b := by
  induction t generalizing x d b with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := h.zero
    exact ⟨_,.nil⟩
  | cons f t ih =>
    rw [List.map_cons] at h
    obtain ⟨i,j,y,a,c,l,u,e,rfl,rfl,rfl⟩ := h.cons
    rw [k]
    obtain ⟨z,q⟩ := ih e
    exact ⟨_,(Delta.one f l u).add q⟩

theorem Delta.pullback (p : Setup M s)
    (h : Delta (t.map (fold M s)) x d b) (m : (t++u).Perm s) (r : Delta u y z b) :
    ∃ w, Delta t x w b ∧ d%(M/2)=w%(M/2) := by
  induction t generalizing x d b u y z with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := h.zero
    exact ⟨_,.nil,rfl⟩
  | cons f t ih =>
    rw [List.map_cons] at h
    obtain ⟨i,j,w,a,c,l,v,P,rfl,rfl,rfl⟩ := h.cons
    change Delta u y z (xor (xor (f.bit i) (f.bit j)) c) at r
    have W := (Delta.one f l v).add r
    rw [show ∀ a b : Bool,xor a (xor a b)=b by decide] at W
    have K : (t++(f::u)).Perm s := List.perm_middle.trans m
    obtain ⟨a',g,q⟩ := ih P K W
    have G := g.add r
    rw [show ∀ a b : Bool,xor b (xor a b)=a by decide] at G
    have B := sameStart (f:=f) (t:=t++u) m l v G
    have e : f∈s := m.mem_iff.mp (by simp)
    refine ⟨_,(Delta.one f l v).add g,congrPlus ?_ q⟩
    rw [Int.sub_emod,(folded p e l).1,(folded p e v).1,←Int.sub_emod,B]
    congr 1;omega

theorem returns (p : Setup M s) (h : Delta (s.map (fold M s)) x d false) :
    ∃ z, Delta s x z false ∧ d%(M/2)=z%(M/2) :=
  h.pullback p (by simp) .nil

#print axioms returns
end RegisterLimit.Readout.Cut

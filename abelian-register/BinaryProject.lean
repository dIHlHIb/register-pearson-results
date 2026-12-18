import BinaryCover
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


variable {r : G → G}

theorem enlarge (h : Projects S g P r) (s : Sub S) (l : S x) (e : ¬P x) (u : P (x+x))
    (c : cycles g y) (m : y+y=r (x+x)) :
    ∃ Q t, Projects S g Q t ∧ card P<card Q := by
  classical
  let Q := fun z => P z ∨ ∃ v, P v ∧ z=x+v
  let t := fun z => if P z then r z else y+r (-x+z)
  have old {z} (l : P z) : t z=r z := if_pos l
  have new {z} (l : P z) : t (x+z)=y+r z := by
    have n : ¬P (x+z) := by
      intro q
      have := h.closed.add q (h.closed.neg l)
      rw [add_assoc,opposite,rightZero] at this;contradiction
    unfold t;rw [if_neg n,←add_assoc,neg_add,zero_add]
  have a {i j} (p : P i) (q : P j) : Q (i+j) ∧ t (i+j)=t i+t j :=
    ⟨.inl (h.closed.add p q),by rw [old (h.closed.add p q),h.add _ _ p q,old p,old q]⟩
  have b {i j} (p : P i) (q : P j) : Q (x+i+j) ∧ t (x+i+j)=t (x+i)+t j := by
    rw [add_assoc,new (h.closed.add p q),h.add _ _ p q,new p,old q,add_assoc]
    exact ⟨.inr ⟨_,h.closed.add p q,rfl⟩,rfl⟩
  have sum : ∀ i j, Q i → Q j → Q (i+j) ∧ t (i+j)=t i+t j := by
    rintro i j (p|⟨v,p,rfl⟩) (q|⟨w,q,rfl⟩)
    · exact a p q
    · rw [add_comm i,add_comm (t i)];exact b q p
    · exact b p q
    rw [shuffle x v x w,new p,new q,shuffle y (r v) y (r w),m,←h.add _ _ p q]
    exact ⟨.inl (h.closed.add u (h.closed.add p q)),by
      rw [old (h.closed.add u (h.closed.add p q)),h.add _ _ u (h.closed.add p q)]⟩
  have add : Sub Q := ⟨.inl h.closed.zero,fun p q => (sum _ _ p q).1⟩
  refine ⟨Q,t,⟨add,?_,.inl h.member,(old h.member).trans h.fix,?_,fun i j p q => (sum i j p q).2⟩,
    inc (fun _ p => .inl p) e (.inr ⟨0,h.closed.zero,(rightZero x).symm⟩)⟩
  · rintro _ (v|⟨z,p,rfl⟩)
    · exact h.sub _ v
    exact s.add l (h.sub _ p)
  rintro _ (v|⟨z,p,rfl⟩)
  · rw [old v];exact h.image _ v
  rw [new p];exact (cyclesSub g).add c (h.image _ p)

theorem projection (s : Sub S) (l : S g) (d : Period g (2^(b+1)))
    (k : ∀ x, S x → mul x (2^(b+1))=0) :
    ∃ r, Projects S g S r := by
  let good := fun a => ∃ P r, Projects S g P r ∧ card P=a
  have start : Projects S g (cycles g) id :=
    ⟨cyclesSub _,by rintro _ ⟨i,rfl⟩;exact s.times l i,contains _,rfl,fun _ p => p,fun _ _ _ _ => rfl⟩
  obtain ⟨n,⟨P,r,h,rfl⟩,top⟩ := natMaximum good (sizeOfGroup G)
    (by rintro _ ⟨P,_,_,rfl⟩;exact bound P) ⟨_,_,_,start,rfl⟩
  have eq : P=S := by
    funext x;apply propext
    refine ⟨h.sub x,?_⟩
    intro m;apply Classical.byContradiction;intro no
    obtain ⟨z,q,N,w⟩ := nextHalf s m no (b:=b+1) (by rw [k _ m];exact h.closed.zero)
    obtain ⟨y,e,a⟩ := h.root d (k _ q) w
    obtain ⟨Q,t,v,i⟩ := enlarge h s q N w e a
    have := top _ ⟨_,_,v,rfl⟩;omega
  subst P;exact ⟨_,h⟩


#print axioms projection
end RegisterLimit.Binary

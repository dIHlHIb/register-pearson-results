import RawStep
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

theorem Delta.onePair {x d : Int} {b : Bool} (h : Delta [f] x d b) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ x=(i:Int)-j ∧ d=f.m i-f.m j ∧
      b=xor (f.bit i) (f.bit j) := by
  obtain ⟨i,j,y,z,c,hi,hj,hd,hx,hz,hb⟩ := h.cons
  obtain ⟨e1,e2,e3⟩ := hd.zero
  subst e3
  exact ⟨i,j,hi,hj,by omega,by omega,by simpa using hb⟩

def Discount (f : Row) (k : Nat) :=
  Offer [f] 0 false (51+(k:Int)) ∨ (Still f ∧ k=1)

theorem Discount.trace (a : Discount f k) (b : Traces f g) : Discount g k := by
  rcases a with ⟨x,h,l⟩|⟨p,r⟩
  · obtain ⟨i,j,t,u,rfl,m,v⟩ := h.onePair
    have eq : f.bit i=f.bit j := by
      revert v;cases f.bit i <;> cases f.bit j <;> decide
    obtain ⟨y,z⟩ := b _ _ t u (by omega) eq
    have D := Delta.one g t u
    rw [y,z,Int.sub_self,Bool.xor_self] at D
    exact .inl ⟨_,D,l⟩
  exact .inr ⟨b _ _ (by decide) (by decide) p.1 p.2,r⟩

inductive Saved : List Row → Nat → Prop
  | nil : Saved [] 0
  | cons {f k t n} : Discount f k → Saved t n → Saved (f::t) (n+k)

theorem Saved.trace {F : Row → Row} (a : Saved s k) (t : ∀ f, Traces f (F f)) :
    Saved (s.map F) k := by
  induction a with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.trace (t _)) ih

theorem Saved.expose (p : Saved s k) (v : ∀ f∈s,Few f 5) :
    ∃ (a z : Nat) (t : List Row), Large s a Step ∧ Within t s ∧ t.length≤z ∧ t.length≤7 ∧
      Offer t 0 false (51*(t.length:Int)+z) ∧ (7≤z ∨ k≤a+z) := by
  induction p with
  | nil => exact ⟨0,0,[],⟨[],Within.refl _,rfl,by simp⟩,Within.refl _,by decide,by decide,⟨_,.nil,by decide⟩,.inr (by decide)⟩
  | @cons f k s n e _ ih =>
    obtain ⟨a,z,t,r,w,M,l,u,B⟩ := ih (fun i q => v _ (List.mem_cons_of_mem _ q))
    have S : Within s (f::s) := Within.right [f] s
    obtain ⟨j,P,L,U⟩ := r
    have A : Large (f::s) a Step := ⟨_,P.trans S,L,U⟩
    by_cases q : 7≤z ∨ k=0
    · exact ⟨_,_,_,A,w.trans S,M,l,u,by omega⟩
    have E : Offer [f] 0 false (51+(k:Int)) ∨ (Step f ∧ k=1) := by
      rcases e with g|⟨y,rfl⟩
      · exact .inl g
      rcases rawStep (v f (by simp)) y with x|x
      · exact .inl x
      exact .inr ⟨x,rfl⟩
    rcases E with g|⟨x,rfl⟩
    · exact ⟨_,z+k,_,A,w.cons f,by rw [List.length_cons];omega,by rw [List.length_cons];omega,
        (g.add u).down (by rw [List.length_cons];omega),by omega⟩
    refine ⟨a+1,_,_,⟨_,P.cons f,by rw [List.length_cons,L],?_⟩,w.trans S,M,l,u,by omega⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact x
    exact U _ m

#print axioms Saved.expose
end RegisterLimit.Readout.Cut

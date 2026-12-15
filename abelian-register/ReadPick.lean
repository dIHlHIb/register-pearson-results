import ReadPrice
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {M R N P : Int}
def Seen (s : List Row) (U R : Int) (d : Bool) :=
  ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧ xor b c=d ∧ x-U*z-(y-U*w)=R

theorem Seen.prepend {i j : Nat} (a : Seen s U R b) (e : i≤255) (d : j≤255) (f : Row) :
    Seen (f::s) U (val f U i-val f U j+R) (xor (xor (f.bit i) (f.bit j)) b) := by
  obtain ⟨x,y,z,w,b,c,p,q,rfl,rfl⟩ := a
  refine ⟨_,_,_,_,_,_,.cons i e p,.cons j d q,?_,?_⟩
  · rw [Bool.xor_assoc, Bool.xor_left_comm b,←Bool.xor_assoc]
  unfold val
  rw [Int.mul_add,Int.mul_add];omega

theorem Price.add (a : Price U N M R) (b : Price U K x y) :
    Price U (N+K) (M+x) (R+y) := by
  unfold Price at *
  constructor <;> intro u <;> subst U <;> omega

def Width (s : List Row) (M : Int) := ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧ z-w=M
def Choice (s : List Row) (U M : Int) :=
  ∃ f : Row, ∃ K T, Range f K ∧ Price U (s.length-1 : Int) (M-K) T ∧
    ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j →
      Seen s U (val f U i-val f U j+T) false

theorem choose (s : List Row) (U : Int) :
    ∃ M R b, Width s M ∧ Price U s.length M R ∧ Seen s U R b ∧
      (b=true → Choice s U M) := by
  induction s with
  | nil =>
    refine ⟨0,0,false,⟨_,_,_,_,_,_,.nil,.nil,rfl⟩,by simp [Price],
      ⟨_,_,_,_,_,_,.nil,.nil,rfl,by simp⟩,by simp⟩
  | cons f t ih =>
    obtain ⟨M,R,b,⟨x,y,z,w,u,v,h,l,rfl⟩,p,e,skip⟩ := ih
    obtain ⟨a,d,ha,hd,range⟩ := whole f.m
    obtain ⟨i,j,hi,hj,m⟩ := whole (val f U)
    have tag := rowPrice (f:=f) range m
    refine ⟨f.m a-f.m d+(z-w),_,_,⟨_,_,_,_,_,_,.cons a ha h,.cons d hd l,by omega⟩,
      ?_,e.prepend hi hj f,?_⟩
    · rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_comm]
      exact tag.add p
    intro diff
    cases b with
    | false =>
      refine ⟨f,_,R,range,?_,?_⟩
      · rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel,
          show f.m a-f.m d+(z-w)-(f.m a-f.m d)=z-w by omega];exact p
      intro k l a c eq
      simpa only [eq,Bool.xor_self,Bool.false_xor] using e.prepend a c f
    | true =>
      have same : xor (f.bit i) (f.bit j)=false := by
        cases u : xor (f.bit i) (f.bit j) <;> rw [u] at diff <;> first | rfl | contradiction
      obtain ⟨g,A,T,v,fee,can⟩ := skip rfl
      refine ⟨g,A,val f U i-val f U j+T,v,?_,?_⟩
      · have pp := tag.add fee
        rw [List.length_cons,Int.natCast_add,Int.natCast_one]
        rw [show 1+((t.length:Int)-1)=t.length+1-1 by omega,
          show f.m a-f.m d+(z-w-A)=f.m a-f.m d+(z-w)-A by omega] at pp
        exact pp
      intro k l hk hl eq
      have t := (can k l hk hl eq).prepend hi hj f
      rwa [same,Bool.false_xor,Int.add_left_comm] at t
#print axioms choose

end RegisterLimit.Readout

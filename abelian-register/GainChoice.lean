import GainMid
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}

def Plan (N n E : Nat) (w : Int) :=
  ∃ (h : Nat) (s : List Int), 1≤h ∧ h≤N+1 ∧ s.length=n ∧ (∀ c∈s, (0:Int)≤c) ∧
    s.sum≤(E:Int) ∧ cost N h s≤w

theorem Plan.raise (p : Plan N n E v) (a : v≤w) : Plan N n E w := by
  obtain ⟨h,s,u,k,e,t,r,b⟩ := p
  exact ⟨h,s,u,k,e,t,r,Int.le_trans b a⟩

theorem constantCost (j : h≤N+1) : price N h 0=N := by
  unfold price;rw [Int.zero_mul];omega

theorem costHead (N h : Nat) (x : Int) (s : List Int) : cost N h (x::s)=price N h x+cost N h s := rfl

theorem binaryPlan (N E n : Nat) : Plan N n E (binaryCost N E n) := by
  let h := N/2+1
  have j : h≤N+1 := by unfold h;omega
  have f : price N h 1=(N:Int)-saving N := by
    unfold price h saving;rw [Int.one_mul];omega
  suffices ∃ s : List Int, s.length=n ∧ (∀ c∈s, 0≤c) ∧ s.sum=((min E n:Nat):Int) ∧
      cost N h s=binaryCost N E n by
    obtain ⟨s,e,b,m,p⟩ := this
    exact ⟨h,s,by unfold h;omega,j,e,b,by omega,by omega⟩
  induction n generalizing E with
  | zero => exact ⟨[],rfl,by simp,by simp,by simp [cost,binaryCost]⟩
  | succ n ih =>
    cases E with
    | zero =>
      obtain ⟨s,e,b,m,p⟩ := ih 0
      refine ⟨0::s,by simp [e],by simp;exact b,?_,?_⟩
      · simp at m ⊢;exact m
      rw [costHead,constantCost j,p]
      simp only [binaryCost,Nat.zero_min,Int.natCast_succ,Int.mul_add,Int.mul_one];omega
    | succ E =>
      obtain ⟨s,e,b,m,p⟩ := ih E
      refine ⟨1::s,by simp [e],?_,?_,?_⟩
      · intro c hc;rcases List.mem_cons.mp hc with rfl|hg
        · omega
        exact b _ hg
      · rw [List.sum_cons];omega
      rw [costHead,f,p]
      have g : min (E+1) (n+1)=min E n+1 := by omega
      simp only [binaryCost,g,Int.natCast_succ,Int.mul_add,Int.mul_one];omega

theorem oriented (e : Limited N l b) (he : 0<E) (hi : 0≤direction N l) :
    ∃ j, NearHit N E l b j ∧ Plan N l.length E j := by
  by_cases low : spend N l≤E
  · obtain ⟨h,i,j,hp,hn,p,u,w,m⟩ := zeroChoice e hi
    refine ⟨j,⟨i,j,0,p,?_,?_,Int.le_refl _⟩,h,caps N l,hp,hn,by simp [caps],?_,low,m⟩
    · rw [Int.zero_mul];omega
    · rw [Int.zero_mul];omega
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    unfold cap;omega
  refine ⟨_,?_,binaryPlan N E l.length⟩
  by_cases k : (E:Int)≤direction N l
  · exact highWrap e he k
  exact lowWrap e hi (by omega) (by omega)

theorem pickPlan (e : Limited N l b) (he : 0<E) :
    ∃ i j k : Int, Pick N l i j ∧ -(2*b)≤i-k*E ∧ i-k*E≤2*b ∧ Plan N l.length E j := by
  by_cases hi : 0≤direction N l
  · obtain ⟨v,⟨i,j,k,p,a,d,c⟩,t⟩ := oriented e he hi
    exact ⟨_,_,_,p,a,d,t.raise c⟩
  obtain ⟨v,⟨i,j,k,p,a,d,c⟩,t⟩ := oriented e.flip he (by rw [flipDirection];omega)
  have r := p.flip
  rw [flipTwice] at r
  rw [show (flipRows l).length=l.length by simp [flipRows]] at t
  exact ⟨_,_,-k,r,by rw [Int.neg_mul];omega,by rw [Int.neg_mul];omega,t.raise c⟩

#print axioms pickPlan
end RegisterLimit

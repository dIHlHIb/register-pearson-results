import Steps
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

def ModOffer (M : Int) (s : List Row) (d : Int) (b : Bool) (x : Int) :=
  ∃ z, z%M=d%M ∧ Offer s z b x

theorem ModOffer.add (p : ModOffer M s d b x) (q : ModOffer M t z c y) :
    ModOffer M (s++t) (d+z) (xor b c) (x+y) := by
  obtain ⟨_,a,r⟩ := p
  obtain ⟨_,e,k⟩ := q
  exact ⟨_,congrPlus a e,r.add k⟩

theorem oneOffset (h : MatchStep Q x b f) (l : -1≤d) (r : d≤1) :
    ModOffer (16*(Q:Int)) [f] (x*d) (wire b d) (51+52*d) := by
  obtain ⟨_,a,p,q,t⟩ := h
  rcases show d= -1 ∨ d=0 ∨ d=1 by omega with rfl|rfl|rfl
  · exact ⟨_,by simpa using congrMinus a,by simpa [wire] using t⟩
  · exact ⟨0,by simp,by simpa [wire] using p⟩
  exact ⟨_,by simpa using a,by simpa [wire] using q⟩

theorem smallOffsets (h : ∀ f∈s, MatchStep Q x b f) (l : -(s.length:Int)≤d)
    (r : d≤s.length) :
    ModOffer (16*(Q:Int)) s (x*d) (wire b d) (51*(s.length:Int)+52*d) := by
  induction s generalizing d with
  | nil =>
    have : d=0 := by simp at *;omega
    subst d
    exact ⟨0,by simp,_,by simpa [wire] using Delta.nil,by simp⟩
  | cons f t ih =>
    rw [List.length_cons] at *
    let e := if d<0 then (-1:Int) else if d>0 then 1 else 0
    have F := oneOffset (d:=e) (h f (by simp)) (by unfold e;split <;> simp <;> split <;> omega)
      (by unfold e;split <;> simp <;> split <;> omega)
    have H := ih (d:=d-e) (fun g m => h g (List.mem_cons_of_mem _ m))
      (by unfold e;repeat' first | omega | split) (by unfold e;repeat' first | omega | split)
    have A := F.add H
    rw [←Int.mul_add,←wireAdd,show e+(d-e)=d by omega,
        show 51+52*e+(51*(t.length:Int)+52*(d-e))=51*↑(t.length+1)+52*d by omega] at A
    exact A

def Walk (Q : Nat) (s : List Row) (x : Int) (b : Bool) (n : Nat) :=
  ∀ d : Int, -(n:Int)≤d → d≤n →
    ModOffer (16*(Q:Int)) s (x*d) (wire b d) (51*(s.length:Int)+52*d)

def Doubles (Q : Nat) (x : Int) := (x+x)%(16*(Q:Int))=2%(16*(Q:Int))

theorem Walk.extend (a : Doubles Q x) (p : Walk Q s x b n) (l : 1≤n)
    (e : Doubles Q y) (r : ∀ u∈[f,g], MatchStep Q y c u) :
    Walk Q ([f,g]++s) x b (n+2) := by
  intro d k w
  let z := if d< -(n:Int) then (-2:Int) else if (n:Int)<d then 2 else 0
  have u : z= -2 ∨ z=0 ∨ z=2 := by unfold z;repeat' first | omega | split
  have C : (y*z)%(16*(Q:Int))=(x*z)%(16*(Q:Int)) := by
    have G := e.trans a.symm
    rcases u with Z|Z|Z
    · rw [Z,show y*(-2)= -(y+y) by omega,show x*(-2)= -(x+x) by omega]
      exact congrMinus G
    · rw [Z];simp
    rw [Z,show y*2=y+y by omega,show x*2=x+x by omega];exact G
  obtain ⟨i,t,U⟩ := smallOffsets (d:=z) r (by simp;omega) (by simp;omega)
  rw [show wire c z=wire b z by unfold wire;rw [if_neg (by omega),if_neg (by omega)]] at U
  have B : ModOffer (16*(Q:Int)) [f,g] (x*z) (wire b z) (51*([f,g].length:Int)+52*z) :=
    ⟨i,t.trans C,U⟩
  have E := B.add (p (d-z) (by unfold z;repeat' first | omega | split)
    (by unfold z;repeat' first | omega | split))
  rw [←Int.mul_add,←wireAdd,show z+(d-z)=d by omega] at E
  obtain ⟨_,z,W⟩ := E
  exact ⟨_,z,W.down (by rw [List.length_append];omega)⟩

theorem walks (n : Nat) (e : LinkedSteps Q v) (r : Large v (2*n+3) OddStep) :
    ∃ x b t, x%2=1 ∧ Doubles Q x ∧ Within t v ∧ t.length=2*n+2 ∧
      Walk Q t x b (2*n+1) := by
  induction n generalizing v with
  | zero =>
    obtain ⟨f,g,x,y,b,w,o,u,h,k⟩ := twoFlags r
    obtain ⟨A,B⟩ := e _ _ w _ _ _ h k (by omega)
    have E (j : Row) (m : j∈[f,g]) : MatchStep Q x b j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨_,rfl,h⟩
      exact ⟨_,A.symm,k⟩
    exact ⟨x,b,_,o,B,w,rfl,fun d l r => smallOffsets E (by simp;omega) (by simp;omega)⟩
  | succ n ih =>
    obtain ⟨f,g,x,y,b,w,o,u,h,k⟩ := twoFlags (r.reduce (by omega) (fun _ p => p))
    obtain ⟨A,B⟩ := e _ _ w _ _ _ h k (by omega)
    have E (j : Row) (m : j∈[f,g]) : MatchStep Q x b j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨_,rfl,h⟩
      exact ⟨_,A.symm,k⟩
    obtain ⟨t,T⟩ := w
    have I : Within t v := ⟨_,List.perm_append_comm.trans T⟩
    obtain ⟨z,c,m,O,D,⟨j,P⟩,L,F⟩ := ih (fun f g w => e _ _ (w.trans I))
      (r.after T (by simp;omega))
    refine ⟨z,c,[f,g]++m,O,D,⟨j,by rw [List.append_assoc];exact (P.append_left _).trans T⟩,
      by simp [L];omega,?_⟩
    rw [show 2*(n+1)+1=2*n+1+2 by omega]
    exact Walk.extend D F (by omega) B E

#print axioms walks

theorem bulkOffsets (a : (x+x)%(16*(Q:Int))=2%(16*(Q:Int)))
    (h : Extras Q s) (v : Walk Q t x b 11)
    {j : Nat} (p : j≤Q) (l : -11≤d) (r : d≤11) :
    ModOffer (16*(Q:Int)) (s++t) (x*(8*j+d)) (wire b (8*j+d))
      (51*((s++t).length:Int)+52*(8*j+d)-8*j) := by
  have A : ModOffer (16*(Q:Int)) s (x*(8*j)) false (51*(s.length:Int)+408*j) := by
    refine ⟨_,?_,longMoves h j p⟩
    rw [show x*(8*(j:Int))=(x+x)*(4*j) by
      rw [show x+x=x*2 by omega,Int.mul_assoc,←Int.mul_assoc (2:Int) 4];rfl]
    rw [Int.mul_emod (x+x),a,←Int.mul_emod,←Int.mul_assoc];rfl
  have B := A.add (v d l r)
  rw [←Int.mul_add,Bool.false_xor] at B
  rw [wireAdd,show wire b (8*(j:Int))=false by unfold wire;rw [if_neg (by omega)],
      Bool.false_xor,List.length_append]
  obtain ⟨_,g,o⟩ := B
  exact ⟨_,g,o.down (by omega)⟩

#print axioms bulkOffsets
end RegisterLimit.Readout.Cut

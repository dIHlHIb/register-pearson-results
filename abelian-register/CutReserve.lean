import CutRuler
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {A : Int} {B : Bool}

theorem exactBalance (h : Calibrated Q s) (fit : ExactFit Q s) (p : Within t s)
    (len : t.length=2*n) (small : n≤Q) (high : TopPath Q n t) (low : Same t x a)
    (l : (16*(Q:Int)) ∣ x) : a≤102*(n:Int) := by
  obtain ⟨u,v⟩ := p
  have := h.big
  obtain ⟨j,m,k,o⟩ := (cohort h).after (k:=2*(Q-n)+3) v (by omega)
  have r : Within u s := ⟨t,List.perm_append_comm.trans v⟩
  obtain ⟨y,b,c,⟨d,g,e⟩,H⟩ := twoPaths (n:=Q-n) h (m.trans r) (by omega) o
  have big : TopPath Q Q (t++y) := by
    have := high.add (show TopPath Q (Q-n) y from H)
    rwa [Nat.add_sub_of_le (by omega)] at this
  have w : Within (t++y) s := by
    obtain ⟨z,q⟩ := b.trans m
    exact ⟨z,by rw [List.append_assoc];exact (q.append_left t).trans v⟩
  have := halfBound h fit w (by rw [List.length_append];omega) big (low.append g)
    (Int.dvd_add l (Int.dvd_iff_emod_eq_zero.mpr e))
  omega

def Reserves (Q : Nat) (s : List Row) :=
  ∀ d : Int, d=1 ∨ d= -1 → Large s 57 (Demand Q d (12*(51+52*d)))

def Rescue (Q : Nat) (A : Int) (n : Nat) (d : Int) (t : List Row) :=
  ∃ x a, Same t x a ∧ x%(16*(Q:Int))=((2*(n:Int)*d)*A)%(16*(Q:Int)) ∧
    2*(n:Int)*(51+52*d)≤a

theorem rescue (r : Ruler Q A B s) (p : Within t s) (l : 2*n+3≤t.length)
    (k : d=1 ∨ d= -1) (all : ∀ f∈t,Demand Q d (12*(51+52*d)) f) :
    ∃ u, Within u t ∧ u.length=2*n ∧ TopPath Q n u ∧ Rescue Q A n d u := by
  induction n generalizing t with
  | zero =>
    have g : Same [] 0 0 := ⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩
    exact ⟨[],⟨t,List.Perm.refl _⟩,rfl,⟨_,g,by simp⟩,_,_,g,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨f,g,u,q,⟨x,X,z,E,c⟩,b⟩ := bidTeam r.cal p (by omega) all
    have w : Within u t := ⟨[f,g],List.perm_append_comm.trans q⟩
    have L := q.length_eq
    rw [List.length_cons,List.length_cons] at L
    obtain ⟨v,⟨t',e⟩,l,j,y,Y,h,G,K⟩ := ih (w.trans p) (by omega) (fun _ m => all _ (w.sub m))
    have U : Within [f,g] s := Within.trans (t:=t) ⟨u,q⟩ p
    have M : Offset [f,g] x (wire B (2*(↑(1:Nat):Int)*d)) := by
      obtain ⟨_,_,_,_,_,m,o,rfl,_⟩ := z
      exact ⟨_,_,_,_,_,_,m,o,rfl,by unfold wire;split <;> first | omega | simp⟩
    have H := r.correct U (by simp) M (by omega) (by omega) E
    rw [show n+1=1+n by omega]
    refine ⟨f::g::v,⟨t',((e.cons g).cons f).trans q⟩,by simp [l];omega,b.add j,_,_,
        z.append h,?_,?_⟩
    · rw [Int.natCast_add,Int.mul_add,Int.add_mul,Int.add_mul]
      exact congrPlus H G
    rw [Int.natCast_add,Int.mul_add 2,Int.add_mul]
    omega

theorem pairBudget (r : Ruler Q A B s) (fit : ExactFit Q s) (p : Within [f,g] s)
    (m : Reserves Q s) (top : TopPath Q 1 [f,g]) (v : Same [f,g] x y)
    (l : -51≤d) (u : d≤51) (even : d%2=0) (q : x%(16*(Q:Int))=(d*A)%(16*(Q:Int))) :
    y-52*d≤102 := by
  obtain ⟨a,n,t,i,e⟩ : ∃ (a : Int) (n : Nat), (a=1 ∨ a= -1) ∧ n≤26 ∧ 2*(n:Int)*a= -d := by
    by_cases b : 0≤d
    · exact ⟨-1,(d/2).toNat,Or.inr rfl,by omega,by omega⟩
    exact ⟨1,(-d/2).toNat,Or.inl rfl,by omega,by omega⟩
  obtain ⟨w,j⟩ := p
  obtain ⟨k,b,o,h⟩ := (m a t).after (k:=55) j (by simp)
  have z : Within w s := ⟨[f,g],List.perm_append_comm.trans j⟩
  obtain ⟨T,v',S,L,W,c,g',X,Y⟩ := rescue (n:=n) r (b.trans z) (by omega) t h
  obtain ⟨t',V⟩ := v'.trans b
  have r1 : Within ([f,g]++T) s := ⟨t',by rw [List.append_assoc];exact (V.append_left _).trans j⟩
  have zero := congrPlus q X
  rw [e,Int.neg_mul,Int.add_right_neg,Int.zero_emod] at zero
  have := exactBalance r.cal fit r1 (by simp [S];omega) (by have := r.cal.big;omega)
    (top.add L) (v.append g') (Int.dvd_iff_emod_eq_zero.mpr zero)
  rw [Int.mul_add,Int.mul_left_comm (2*(n:Int)) 52 a,e] at Y
  omega

#print axioms pairBudget
end RegisterLimit.Readout.Cut

import LiftGap
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

theorem silentPair (h : Calibrated Q s) (p : Within [f,g] s)
    (u : Silent Q f b) (v : Silent Q g b) :
    ∃ d, Same [f,g] d 102 ∧ d%(16*(Q:Int))=0 := by
  obtain ⟨i,j,a,k,w,r⟩ := u
  obtain ⟨x,y,c,l,m,t⟩ := v
  have hi := Run.cons (f:=f) i k (.cons (f:=g) x l .nil)
  have lo := Run.cons (f:=f) j (by omega) (.cons (f:=g) y (by omega) .nil)
  have e : xor (f.bit i) (xor (g.bit x) false)=xor (f.bit j) (xor (g.bit y) false) := by
    have eq := r.trans t.symm
    revert eq
    cases f.bit i <;> cases f.bit j <;> cases g.bit x <;> cases g.bit y <;> decide
  rw [e] at hi
  have D : 2*(Q:Int) ∣ f.m i+(g.m x+0)-(f.m j+(g.m y+0)) := by
    rw [show f.m i+(g.m x+0)-(f.m j+(g.m y+0))=f.m i-f.m j+(g.m x-g.m y) by omega]
    exact Int.dvd_add w m
  obtain ⟨z,r,u,v⟩ := h.short p (by simp) hi lo (Int.dvd_trans (downEight h) D)
  simp only [List.length_cons,List.length_nil] at u v
  have q := congrDown r (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
  rw [Int.dvd_iff_emod_eq_zero.mp D] at q
  have := h.big
  have := nearUnique (y:=0) (q.symm.trans (Int.zero_emod _).symm) (by omega) (by omega)
  exact ⟨_,⟨_,_,_,_,_,hi,lo,rfl,by omega⟩,by rw [r,this,Int.zero_emod]⟩

def Shade (Q n : Nat) (f : Row) :=
  ∃ b, Silent Q f b ∧ n=(if b then 2 else 0)+(if flip f then 1 else 0)

def Cooperative (Q : Nat) (f : Row) := Thin f ∧ ¬Exceptional Q f

theorem chooseTeam (h : Calibrated Q s) (p : Within t s) (len : 5≤t.length)
    (all : ∀ f∈t, Cooperative Q f) :
    ∃ f g v, (f::g::v).Perm t ∧
      (∃ x, Same [f,g] x 102 ∧ x%(16*(Q:Int))=0) ∧
      (∃ y, Same [f,g] y 510 ∧ y%(16*(Q:Int))=8) := by
  have e : Large t t.length (fun f => ∃ n, n<4 ∧ Shade Q n f) := by
    refine ⟨t,Within.refl _,rfl,?_⟩
    intro f m
    obtain ⟨b,q⟩ := silentGap h.big (all f m).2
    exact ⟨_,by split <;> split <;> decide,b,q,rfl⟩
  obtain ⟨n,_,r,m,l,w⟩ := chooseClass (A:=Shade Q) (m:=2) e (by omega)
  match r with
  | [] | [_] | _::_::_::_ => simp at l
  | [f,g] =>
    obtain ⟨b,u,i⟩ := w f (by simp)
    obtain ⟨c,o,j⟩ := w g (by simp)
    have color : b=c ∧ flip f=flip g := by
      have k := i.symm.trans j
      revert k
      cases b <;> cases c <;> cases flip f <;> cases flip g <;> decide
    rw [←color.1] at o
    have z := m.trans p
    let d := team f g (all f (m.sub (by simp))).1 (all g (m.sub (by simp))).1 color.2
    obtain ⟨v,r⟩ := m
    exact ⟨f,g,v,r,silentPair h z u o,d.step,show FullPair d from teamFull,h.law d z⟩

#print axioms chooseTeam
end RegisterLimit.Readout

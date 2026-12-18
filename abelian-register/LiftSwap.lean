import LiftPairs
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

theorem wideSwap (h : TightFit Q (pack (i::j::p)++t)) (l : p.length+1=Q) :
    i.step%(16*(Q:Int))=j.step%(16*(Q:Int)) := by
  have a : TightFit Q (pack (i::p)++j.left::j.right::t) := by
    have v := h.reorder (packPerm ((show (p++[j]).Perm (j::p) by simp).cons i)
      |>.append_right t)
    simpa [pack,List.append_assoc] using v
  have c := h.reorder ((packPerm (List.Perm.swap i j p)).append_right t)
  have b : TightFit Q (pack (j::p)++i.left::i.right::t) := by
    have v := c.reorder (packPerm ((show (p++[i]).Perm (i::p) by simp).cons j)
      |>.append_right t)
    simpa [pack,List.append_assoc] using v
  obtain ⟨k,lq⟩ := h.dim
  obtain ⟨x,u⟩ := liftPairs (k:=k) a (by rw [List.length_cons,l,lq])
  obtain ⟨y,v⟩ := liftPairs (k:=k) b (by rw [List.length_cons,l,lq])
  rw [travel] at u v
  rw [wideInt lq 3] at u v
  have u' : (i.step+travel p)%(16*(Q:Int))=(8*(Q:Int))%(16*(Q:Int)) := by
    rw [u,Int.mul_add,Int.mul_one,←Int.mul_assoc]
    change (8*(Q:Int)*2*x+8*(Q:Int))%(16*(Q:Int))=_
    rw [show 8*(Q:Int)*2=16*Q by omega,Int.add_comm,Int.add_mul_emod_self_left]
  have v' : (j.step+travel p)%(16*(Q:Int))=(8*(Q:Int))%(16*(Q:Int)) := by
    rw [v,Int.mul_add,Int.mul_one,←Int.mul_assoc]
    change (8*(Q:Int)*2*y+8*(Q:Int))%(16*(Q:Int))=_
    rw [show 8*(Q:Int)*2=16*Q by omega,Int.add_comm,Int.add_mul_emod_self_left]
  have z := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (u'.trans v'.symm)
  rwa [show i.step+travel p-(j.step+travel p)=i.step-j.step by omega,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero] at z

theorem wideCompat (h : TightFit Q s) (a : (i.left::i.right::t).Perm s) (m : Present t j) :
    i.step%(16*(Q:Int))=j.step%(16*(Q:Int)) := by
  obtain ⟨v,b⟩ := m
  have c := ((b.cons i.right).cons i.left).trans a
  have u : Within v s := ⟨[i.left,i.right,j.left,j.right],List.perm_append_comm.trans c⟩
  have len := c.length_eq
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  obtain ⟨p,k,_,r,q⟩ := h.get u (Q-1) (by have := h.size;have := h.big;omega)
  exact wideSwap (i:=i) (j:=j) (t:=r)
    (h.reorder ((((q.cons j.right).cons j.left).cons i.right).cons i.left |>.trans c)) (by have := h.big;omega)

theorem wideStep (h : TightFit Q s) (a : Present s i) (b : Present s j) :
    i.step%(16*(Q:Int))=j.step%(16*(Q:Int)) := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,b⟩ := b
  obtain ⟨l,x,y,z⟩ := overlap (f:=i.left) (g:=i.right) (t:=t)
    (x:=j.left) (y:=j.right) (u:=u) a b
  have v : Within t s := ⟨[i.left,i.right],List.perm_append_comm.trans a⟩
  have len := a.length_eq
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  obtain ⟨p,k,_,r⟩ := h.get (x.trans v) 1 (by have := h.size;have := h.big;omega)
  cases p with
  | nil => contradiction
  | cons w p =>
    have m : Present l w := Within.trans (s:=[w.left,w.right]) (t:=pack (w::p))
      ⟨pack p,List.Perm.refl _⟩ r
    exact (wideCompat (i:=i) (t:=t) (j:=w) h a (m.trans x)).trans
      (wideCompat (i:=j) (t:=u) (j:=w) h b (m.trans y)).symm

#print axioms wideStep
end RegisterLimit.Readout

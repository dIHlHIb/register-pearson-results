import PairedSupply
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}

variable {p : List Duo} {i j : Duo}

def Present (s : List Row) (i : Duo) := Within [i.left,i.right] s

theorem swapPair (h : Better (pack (i::j::p)++t) wide) (l : p.length=63) :
    i.step%1024=j.step%1024 := by
  have a : Better (pack (i::p)++j.left::j.right::t) wide := by
    have v := h.reorder (packPerm ((show (p++[j]).Perm (j::p) by simp).cons i)
      |>.append_right t)
    simpa [pack,List.append_assoc] using v
  have c := h.reorder ((packPerm (List.Perm.swap i j p)).append_right t)
  have b : Better (pack (j::p)++i.left::i.right::t) wide := by
    have v := c.reorder (packPerm ((show (p++[i]).Perm (i::p) by simp).cons j)
      |>.append_right t)
    simpa [pack,List.append_assoc] using v
  obtain ⟨x,u⟩ := dyadic (k:=6) a (by simp [l])
  obtain ⟨y,v⟩ := dyadic (k:=6) b (by simp [l])
  rw [travel] at u v
  change i.step+travel p=512*(2*x+1) at u
  change j.step+travel p=512*(2*y+1) at v
  omega

theorem compatible (h : Better s wide) (a : (i.left::i.right::t).Perm s) (m : Present t j) :
    i.step%1024=j.step%1024 := by
  obtain ⟨v,b⟩ := m
  have c := ((b.cons i.right).cons i.left).trans a
  have u : Within v s := ⟨[i.left,i.right,j.left,j.right],List.perm_append_comm.trans c⟩
  have len := c.length_eq
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  obtain ⟨p,k,_,r,q⟩ := supply h u 63 (by have := h.size;omega)
  exact swapPair (i:=i) (j:=j) (t:=r)
    (h.reorder ((((q.cons j.right).cons j.left).cons i.right).cons i.left |>.trans c)) k

theorem universalStep (h : Better s wide) (a : Present s i) (b : Present s j) :
    i.step%1024=j.step%1024 := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,b⟩ := b
  obtain ⟨l,x,y,z⟩ := overlap (f:=i.left) (g:=i.right) (t:=t)
    (x:=j.left) (y:=j.right) (u:=u) a b
  have v : Within t s := ⟨[i.left,i.right],List.perm_append_comm.trans a⟩
  have len := a.length_eq
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  obtain ⟨p,k,_,r⟩ := supply h (x.trans v) 1 (by have := h.size;omega)
  cases p with
  | nil => contradiction
  | cons w p =>
    have m : Present l w := Within.trans (s:=[w.left,w.right]) (t:=pack (w::p))
      ⟨pack p,List.Perm.refl _⟩ r
    exact (compatible (i:=i) (t:=t) (j:=w) h a (m.trans x)).trans
      (compatible (i:=j) (t:=u) (j:=w) h b (m.trans y)).symm

/-- One common calibration for all admissible pairs of rows. -/
theorem commonStep (h : Better s wide) :
    ∃ d : Int, d%16=8 ∧ ∀ i : Duo, Present s i → i.step%1024=d := by
  obtain ⟨p,n,_,r⟩ := supply h (Within.refl s) 1 (by have := h.size;omega)
  cases p with
  | nil => contradiction
  | cons i p =>
    have a : Present s i := Within.trans (s:=[i.left,i.right]) (t:=pack (i::p))
      ⟨pack p,List.Perm.refl _⟩ r
    refine ⟨i.step%1024,?_,fun j b => universalStep h b a⟩
    obtain ⟨t,m⟩ := a
    obtain ⟨x,e⟩ := dyadic (k:=0) (p:=[i]) (t:=t) (h.reorder m) rfl
    change i.step+0=8*(2*x+1) at e
    omega

#print axioms universalStep
#print axioms commonStep
end RegisterLimit.Readout

import PairedScale
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}

variable {p : List Duo}
def Within (t s : List Row) := ∃ u, (t++u).Perm s

theorem Within.refl (s : List Row) : Within s s := ⟨[],by simp⟩

theorem Within.trans (a : Within s t) (b : Within t u) : Within s u := by
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := b
  exact ⟨k++l,by rw [←List.append_assoc];exact (p.append_right l).trans q⟩

theorem Within.dropHead (v : Within s (f::t)) :
    ∃ l, Within l t ∧ Within l s ∧ s.length≤l.length+1 := by
  classical
  obtain ⟨r,p⟩ := v
  by_cases h : f∈s
  · have q := List.perm_cons_erase h
    have e := q.length_eq
    rw [List.length_cons] at e
    exact ⟨s.erase f,⟨r,((q.append_right r).symm.trans p).cons_inv⟩,
      ⟨[f],List.perm_append_comm.trans q.symm⟩,by omega⟩
  have mem := p.mem_iff.mpr (show f∈f::t by simp)
  have q := List.perm_cons_erase ((List.mem_append.mp mem).resolve_left h)
  have a := ((q.append_left s).trans List.perm_middle).symm.trans p
  exact ⟨s,⟨_,a.cons_inv⟩,Within.refl s,by omega⟩

theorem overlap {x y : Row} (a : (f::g::t).Perm s) (b : (x::y::u).Perm s) :
    ∃ l, Within l t ∧ Within l u ∧ t.length≤l.length+2 := by
  have m : Within t (x::y::u) := ⟨[f,g],List.perm_append_comm.trans (a.trans b.symm)⟩
  obtain ⟨l,r,q,v⟩ := m.dropHead
  obtain ⟨e,i,j,w⟩ := r.dropHead
  exact ⟨e,j.trans q,i,by omega⟩

theorem missAdd (s t : List Row) : missing Thin (s++t)=missing Thin s+missing Thin t := by
  induction s with
  | nil => simp [missing]
  | cons f s ih => rw [List.cons_append,missing,missing,ih];omega

theorem Better.limit (h : Better s wide) (u : Within t s) : missing Thin t≤38 := by
  obtain ⟨v,q⟩ := u
  obtain ⟨n,d,ok⟩ := h
  have e := Ticket.bound (regularTicket (J:=10) s) ok
  have r : missing Thin s≤38 := by rw [n] at e;split at e <;> omega
  rw [←tally (P:=Thin) q, missAdd] at r
  omega

def flip (f : Row) := xor (f.bit 255) (f.bit 0)
def widthEnd (f : Row) := f.m 255-f.m 0

def team (f g : Row) (u : Thin f) (v : Thin g) (h : flip f=flip g) : Duo := by
  refine ⟨f,g,widthEnd f+widthEnd g,?_,?_⟩
  · have hi := Run.cons (f:=f) 255 (by decide) (.cons (f:=g) 255 (by decide) .nil)
    have lo := Run.cons (f:=f) 0 (by decide) (.cons (f:=g) 0 (by decide) .nil)
    have z : xor (f.bit 255) (xor (g.bit 255) false)=xor (f.bit 0) (xor (g.bit 0) false) := by
      unfold flip at h
      revert h
      cases f.bit 255 <;> cases f.bit 0 <;> cases g.bit 255 <;> cases g.bit 0 <;> decide
    rw [z] at hi
    refine ⟨_,_,_,_,_,hi,lo,by unfold widthEnd;omega,by omega⟩
  have a := u.tail (i:=255) (j:=0) (by decide) (by decide)
  have b := v.tail (i:=255) (j:=0) (by decide) (by decide)
  unfold widthEnd;omega

def FullPair (i : Duo) := Same [i.left,i.right] i.step 510

theorem teamFull {u : Thin f} {v : Thin g} {h : flip f=flip g} : FullPair (team f g u v h) := by
  have hi := Run.cons (f:=f) 255 (by decide) (.cons (f:=g) 255 (by decide) .nil)
  have lo := Run.cons (f:=f) 0 (by decide) (.cons (f:=g) 0 (by decide) .nil)
  have z : xor (f.bit 255) (xor (g.bit 255) false)=xor (f.bit 0) (xor (g.bit 0) false) := by
    unfold flip at h
    revert h
    cases f.bit 255 <;> cases f.bit 0 <;> cases g.bit 255 <;> cases g.bit 0 <;> decide
  rw [z] at hi
  change Same [f,g] (widthEnd f+widthEnd g) 510
  exact ⟨_,_,_,_,_,hi,lo,by unfold widthEnd;omega,by omega⟩

theorem teamFirst (h : 3≤s.length) (all : ∀ f∈s, Thin f) :
    ∃ i : Duo, FullPair i ∧ ∃ t, (i.left::i.right::t).Perm s := by
  match s with
  | [] | [_] | [_,_] => simp at h
  | f::g::v::r =>
    have a := all f (by simp)
    have b := all g (by simp)
    have c := all v (by simp)
    by_cases p : flip f=flip g
    · exact ⟨team f g a b p,teamFull,v::r,List.Perm.refl _⟩
    by_cases q : flip f=flip v
    · exact ⟨team f v a c q,teamFull,g::r,(List.Perm.swap _ _ _).cons _⟩
    have t : flip g=flip v := by
      revert p q;cases flip f <;> cases flip g <;> cases flip v <;> decide
    exact ⟨team g v b c t,teamFull,f::r,List.perm_middle (l₁:=[g,v])⟩

theorem matchAll (len : 2*n+1≤s.length) (good : ∀ f∈s, Thin f) :
    ∃ p : List Duo, p.length=n ∧ (∀ i∈p, FullPair i) ∧ Within (pack p) s := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl,by simp,s,List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨i,ii,t,v⟩ := teamFirst (by omega) good
    have e := v.length_eq
    rw [List.length_cons,List.length_cons] at e
    obtain ⟨p,q,o,r,w⟩ := ih (s:=t) (by omega)
      (fun f m => good f (v.mem_iff.mp (by simp [m])))
    exact ⟨i::p,by simp [q],by simp only [List.forall_mem_cons];exact ⟨ii,o⟩,r,((w.cons i.right).cons i.left).trans v⟩

theorem supply (h : Better s wide) (l : Within t s) (n : Nat) (cap : 2*n+39≤t.length) :
    ∃ p : List Duo, p.length=n ∧ (∀ i∈p, FullPair i) ∧ Within (pack p) t := by
  have m := h.limit l
  obtain ⟨r,v,a,b,c⟩ := gather (P:=Thin) (2*n+1) (s:=t) (by omega)
  obtain ⟨p,q,o,w⟩ := matchAll (n:=n) (by omega) c
  exact ⟨p,q,o,w.trans ⟨r,List.perm_append_comm.trans a⟩⟩

#print axioms supply
end RegisterLimit.Readout

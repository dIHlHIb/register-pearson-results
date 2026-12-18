import Calibrate
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}

variable {P Q : Row → Prop} {l : Int}

theorem Within.cons {s t : List Row} (p : Within s t) (f : Row) :
    Within (f::s) (f::t) := by
  obtain ⟨v,p⟩ := p
  exact ⟨v,p.cons f⟩

theorem Within.right (s t : List Row) : Within t (s++t) :=
  ⟨s,List.perm_append_comm⟩

theorem Within.left (s t : List Row) : Within s (s++t) :=
  ⟨t,List.Perm.refl _⟩

theorem Within.sub (e : Within t s) {f : Row} (p : f∈t) : f∈s := by
  obtain ⟨v,l⟩ := e;exact l.mem_iff.mp (List.mem_append.mpr (.inl p))

theorem Within.select (e : Within t s) (h : n≤t.length) :
    ∃ l, Within l s ∧ l.length=n ∧ (∀ f∈l, f∈t) := by
  have w : Within (t.take n) t := ⟨t.drop n,by rw [List.take_append_drop]⟩
  exact ⟨_,w.trans e,by rw [List.length_take,Nat.min_eq_left h],fun _ u => w.sub u⟩

theorem Within.pick (m : f∈s) : Within [f] s := by
  classical
  exact ⟨s.erase f,(List.perm_cons_erase m).symm⟩

theorem Within.pop (p : Within (f::s) t) : Within s t :=
  (Within.right [f] s).trans p

theorem Within.pair (h : Within (f::s) t) (p : g∈s) : Within [f,g] t :=
  ((Within.pick p).cons f).trans h

theorem Aligned.small (h : Aligned s wide) (w : Within t s) (l : t.length≤27)
    (X : Run t x d b) (Y : Run t y a b) (div : 8 ∣ d-a)
    (rep : (d-a)%1024=z%1024) :
    -4*(t.length:Int)-10≤center10 z ∧ center10 z≤4*(t.length:Int)+10 := by
  obtain ⟨v,w⟩ := w
  have e := localDiameter (h.perm w) l X Y div
  unfold center10 at *;omega

def Large (s : List Row) (n : Nat) (P : Row → Prop) :=
  ∃ t, Within t s ∧ t.length=n ∧ ∀ f∈t, P f

theorem Large.reduce (h : Large s n P) (l : k≤n) (a : ∀ f, P f → Q f) :
    Large s k Q := by
  obtain ⟨t,r,e,p⟩ := h
  obtain ⟨u,v,w,z⟩ := r.select (n:=k) (by omega)
  exact ⟨_,v,w,fun f m => a _ (p f (z f m))⟩

open Classical
theorem Large.obtainMany (h : n+missing P s≤s.length) : Large s n P := by
  obtain ⟨t,r,m,l,a⟩ := gather n h
  exact ⟨r,⟨t,List.perm_append_comm.trans m⟩,l,a⟩

theorem coverPair (v : ∀ f∈s, P f ∨ Q f) : missing P s+missing Q s≤s.length := by
  induction s with
  | nil => simp [missing]
  | cons f s ih =>
    have t := ih (fun _ k => v _ (List.mem_cons_of_mem _ k))
    have r := v _ (List.mem_cons_self ..)
    rw [missing,missing,List.length_cons]
    split <;> split <;> first | omega | (rcases r with r|r <;> contradiction)

theorem Large.splitTwo (h : Large s n (fun f => P f ∨ Q f)) (l : k+m≤n+1) :
    Large s k P ∨ Large s m Q := by
  obtain ⟨t,w,e,u⟩ := h
  have z := coverPair u
  by_cases b : k+missing P t≤t.length
  · obtain ⟨p,r,v,q⟩ := Large.obtainMany b
    exact .inl ⟨p,r.trans w,v,q⟩
  obtain ⟨p,r,v,q⟩ := Large.obtainMany (s:=t) (P:=Q) (n:=m) (by omega)
  exact .inr ⟨p,r.trans w,v,q⟩

theorem chooseClass {A : Nat → Row → Prop} (h : Large s n (fun f => ∃ i, i<k ∧ A i f))
    (l : k*(m-1)<n) : ∃ i, i<k ∧ Large s m (A i) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨t,_,e,u⟩ := h
    cases t with
    | nil => simp at e;omega
    | cons f t =>
      obtain ⟨i,j,_⟩ := u f (by simp)
      omega
  | succ k ih =>
    rw [Nat.succ_mul] at l
    have v : Large s n (fun f => A k f ∨ ∃ i, i<k ∧ A i f) := by
      refine h.reduce (Nat.le_refl n) ?_
      rintro f ⟨i,j,a⟩
      by_cases e : i=k
      · subst i;exact .inl a
      exact .inr ⟨i,by omega,a⟩
    rcases v.splitTwo (m:=k*(m-1)+1) (k:=m) (by omega) with a|a
    · exact ⟨k,by omega,a⟩
    obtain ⟨i,b,c⟩ := ih a (by omega)
    exact ⟨i,by omega,c⟩

#print axioms chooseClass
end RegisterLimit.Readout

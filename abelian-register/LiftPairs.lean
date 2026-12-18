import PairedUniform
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

/-- If the proposed bound fails, every message fiber fits in this window.
    Q is a quarter of the row count. -/
structure TightFit (Q : Nat) (s : List Row) : Prop where
  dim : ∃ j : Nat, Q = 2^j
  big : 128≤Q
  size : s.length=4*Q
  fit : ∃ dec, Window (16*(Q:Int)) s dec (204*Q+5)

theorem widePower (h : Q=2^n) (k : Nat) : 2^(n+k)=2^k*Q := by
  rw [h,Nat.pow_add,Nat.mul_comm]

theorem wideInt (h : Q=2^n) (k : Nat) : (2:Int)^(n+k)=2^k*(Q:Int) := by
  have t := congrArg Int.ofNat (widePower h k)
  change ((2^(n+k):Nat):Int)=((2^k*Q:Nat):Int) at t
  rw [Int.natCast_mul,Int.natCast_pow,Int.natCast_pow] at t;exact t

theorem TightFit.reorder (h : TightFit Q s) (q : t.Perm s) : TightFit Q t := by
  obtain ⟨j,b,n,d,v⟩ := h
  exact ⟨j,b,q.length_eq.trans n,d,fun _ _ _ p => v _ _ _ (permInc q _ _ _ p)⟩

theorem TightFit.level (h : TightFit Q s) :
    ∃ k d, 2^k=4*s.length ∧ Window ((2^k:Nat):Int) s d (204*Q+5) := by
  obtain ⟨⟨j,e⟩,_,l,d,v⟩ := h
  have a : 2^(j+4)=16*Q := widePower e 4
  exact ⟨j+4,d,by omega,by rw [a,Int.natCast_mul];exact v⟩

theorem Same.rule (h : TightFit Q (s++t)) (l : Same s d a)
    (gap : 99*(s.length:Int)+41<a)
    (large : 4*s.length+14≤2^k ∨ (2≤s.length ∧ 8*s.length≤2^k)) :
    ¬ (2:Int)^k ∣ d := by
  intro small
  have := h.size
  have := h.big
  obtain ⟨j,d',n,ok⟩ := h.level
  obtain ⟨X,Y,Z,W,B,p,q,rfl,_⟩ := l
  have := blockLimit n ok (by have := h.size;omega) p q small large
  omega

theorem TightFit.tail (h : TightFit Q (pack (p++q)++t)) :
    TightFit Q (pack p++(pack q++t)) := by simpa [List.append_assoc] using h

theorem TightFit.head (h : TightFit Q (pack (p++q)++t)) :
    TightFit Q (pack q++(pack p++t)) := by
  have r := h.reorder ((packPerm (List.perm_append_comm (l₁:=q) (l₂:=p))).append_right t)
  exact TightFit.tail r

/-- A power-of-two block of n pairs has displacement exactly 8n modulo 16n. -/
theorem liftPairs (h : TightFit Q (pack p++t)) (len : p.length=2^k) :
    ∃ z : Int, travel p = (2:Int)^(k+3)*(2*z+1) := by
  induction k generalizing p t with
  | zero =>
    have e : p.length=1 := len
    cases p with
    | nil => contradiction
    | cons j l =>
      have u : l=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at e;omega)
      subst l
      have a := (travelSame [j]).rule (k:=4) h (by rw [packSize];simp) (.inr (by rw [packSize];simp))
      apply notDouble _ a
      simpa [travel] using j.div
  | succ k ih =>
    have large : 1≤2^k := Nat.two_pow_pos k
    have n : p.length=2^k+2^k := by rw [len,Nat.pow_succ,Nat.mul_two]
    let v := p.take (2^k)
    let u := p.drop (2^k)
    have left : v.length=2^k := by simp [v,n]
    have right : u.length=2^k := by simp [u,n]
    have eq : v++u=p := List.take_append_drop _ _
    have hv : TightFit Q (pack (v++u)++t) := by rwa [eq]
    have sum := carryPair (ih hv.tail left) (ih hv.head right)
    rw [←travelAdd,eq,←Int.pow_succ'] at sum
    apply notDouble sum
    rw [←Int.pow_succ']
    apply (travelSame p).rule h
    · rw [packSize];omega
    right
    rw [packSize,len,Nat.pow_add (m:=k+1) (n:=4)]
    change 2≤2*2^(k+1) ∧ 8*(2*2^(k+1))≤2^(k+1)*16
    omega

theorem TightFit.limit (h : TightFit Q s) (u : Within t s) : missing Thin t≤45 := by
  obtain ⟨v,q⟩ := u
  obtain ⟨j,d,n,ok⟩ := h.level
  have r := nearCount n ok (by have := h.size;have := h.big;omega)
  rw [←tally (P:=Thin) q, missAdd] at r
  omega

theorem TightFit.get (h : TightFit Q s) (l : Within t s) (n : Nat) (cap : 2*n+46≤t.length) :
    ∃ p : List Duo, p.length=n ∧ (∀ i∈p, FullPair i) ∧ Within (pack p) t := by
  have m := h.limit l
  obtain ⟨r,v,a,b,c⟩ := gather (P:=Thin) (2*n+1) (s:=t) (by omega)
  obtain ⟨p,q,o,w⟩ := matchAll (n:=n) (by omega) c
  exact ⟨p,q,o,w.trans ⟨r,List.perm_append_comm.trans a⟩⟩

#print axioms liftPairs
end RegisterLimit.Readout

import StableRows
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

variable {P : Row → Prop}

theorem Large.after (p : Large s n P) (v : (t++u).Perm s) (l : k+t.length≤n) :
    Large u k P := by
  have a : Within (show List Row from u) s := ⟨t,List.perm_append_comm.trans v⟩
  obtain ⟨w,e,b,r⟩ := p
  have pick (j : List Row) (x : Within j (t++u)) :
      ∃ y, Within y u ∧ Within y j ∧ j.length≤y.length+t.length := by
    clear a e l v
    induction t generalizing j with
    | nil => exact ⟨j,x,Within.refl _,by simp⟩
    | cons f t ih =>
      obtain ⟨z,u,a,l⟩ := Within.dropHead (t:=t++_) (f:=f) x
      obtain ⟨y,o,m,k⟩ := ih z u
      exact ⟨y,o,m.trans a,by rw [List.length_cons];omega⟩
  obtain ⟨y,m,d,g⟩ := pick w (e.trans ⟨[],by simpa using v.symm⟩)
  obtain ⟨z,a,h,c⟩ := m.select (n:=k) (by omega)
  exact ⟨z,a,h,fun f p => r f (d.sub (c _ p))⟩

def TopPath (Q n : Nat) (t : List Row) :=
  ∃ y, Same t y (510*(n:Int)) ∧ y%(16*(Q:Int))=(8*(n:Int))%(16*(Q:Int))

theorem TopPath.add (a : TopPath Q n t) (b : TopPath Q m u) : TopPath Q (n+m) (t++u) := by
  obtain ⟨x,r,p⟩ := a
  obtain ⟨y,s,q⟩ := b
  exact ⟨x+y,by rw [Int.natCast_add,Int.mul_add];exact r.append s,
    by rw [Int.natCast_add,Int.mul_add];exact congrPlus p q⟩

def ExactFit (Q : Nat) (s : List Row) := ∃ dec, Window (16*(Q:Int)) s dec (204*Q-2)

theorem halfBound (h : Calibrated Q s) (fit : ExactFit Q s) (p : Within v s)
    (len : v.length=2*Q) (high : TopPath Q Q v) (low : Same v x a)
    (step : (16*(Q:Int)) ∣ x) : a≤102*(Q:Int) := by
  apply Int.le_of_not_gt
  intro no
  obtain ⟨y,j,q⟩ := high
  obtain ⟨u,w⟩ := p
  have b := h.big
  have f := h.size
  have g := w.length_eq;rw [List.length_append] at g
  obtain ⟨n,e⟩ := h.dim
  have h' : 7≤n := by
    by_cases k : n≤6
    · have := Nat.pow_le_pow_right (by decide : 0<2) k;omega
    omega
  have ih : Forced (2*Q) := by
    rw [e,←Nat.pow_succ'];exact dyadicForced _ (by omega)
  obtain ⟨d,o,E⟩ := ih u (by omega)
  rw [show 4*((2*Q:Nat):Int)=8*(Q:Int) by omega] at E
  obtain ⟨dec,good⟩ := fit
  have ok : Window (16*(Q:Int)) (v++u) dec (204*Q-2) :=
    fun _ _ _ p => good _ _ _ (permInc w _ _ _ p)
  have stop {a z : Int} (t : Same (v++u) z a) (p : 204*(Q:Int)-1≤a)
      (c : (16*(Q:Int)) ∣ z) : False := by
    obtain ⟨_,_,_,_,_,X,Y,rfl,_⟩ := t
    have e := ok _ _ _ X
    have := ok _ _ _ Y
    rw [congrDiff.mpr c] at e
    omega
  by_cases e : (16*(Q:Int)) ∣ d
  · exact stop (low.append o) (by omega) (Int.dvd_add step e)
  apply stop (j.append o) (by omega)
  have A := carryPair (x:=8*(Q:Int)) (a:=8*(Q:Int)) ⟨0,by omega⟩
    (notDouble E (by rw [show 2*(8*(Q:Int))=16*Q by omega];exact e))
  rw [show 2*(8*(Q:Int))=16*Q by omega] at A
  rw [Int.dvd_iff_emod_eq_zero,congrPlus q (show d%(16*(Q:Int))=d%(16*(Q:Int)) from rfl)]
  exact Int.dvd_iff_emod_eq_zero.mp A



#print axioms halfBound
end RegisterLimit.Readout

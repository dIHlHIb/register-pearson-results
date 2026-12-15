import PriceRefine
namespace TripleSearch

namespace CycleBasis

structure Row where
  r : Int
  a : Int
  b : Int
  c : Int
deriving DecidableEq

/-- Entries are the coefficients of 840*T and 840*P in alternating
order, directly compared with the rational arcs in check_curve.py. -/
structure Line where
  a : Int
  u : Int
  b : Int
  v : Int
  c : Int
  w : Int

def line : Nat → Line
  | 0 => ⟨-840,1680,3360,-3360,280,560⟩
  | 1 => ⟨-672,1512,2856,-2856,308,532⟩
  | 2 => ⟨1308,-72,-3534,2256,2763,-1432⟩
  | 3 => ⟨1350,-72,-3660,2256,2770,-1432⟩
  | 4 => ⟨2160,-612,-5856,3720,1408,-524⟩
  | 5 => ⟨36,804,552,-552,3376,-1836⟩
  | 6 => ⟨4416,-1824,-9888,5712,-1944,1356⟩
  | _ => ⟨2136,-456,-3648,1968,576,-156⟩

def onLine (s : Int) (x : Row) (i : Nat) : Prop :=
  let l := line i
  840*x.a = l.a*s+l.u*x.r ∧ 840*x.b = l.b*s+l.v*x.r ∧ 840*x.c = l.c*s+l.w*x.r

def old (i : Nat) : Int × Int :=
  match i with
  | 0 | 1 => (1,1)
  | 2 | 3 => (4,5)
  | 4 | 5 => (2,3)
  | _ => (3,5)

def oldCharge (s r : Int) (i : Nat) : Prop := (old i).1*r=(old i).2*s

variable {s : Int} {i j : Nat} {x y : Row}

/-- If two lines meet, either the first plus third coordinates
give the required charge, or the projected system is inconsistent. -/
def test (i j : Nat) : Bool :=
  let l := line i
  let k := line j
  let A := l.a-k.a+(l.c-k.c)
  let B := l.u-k.u+(l.w-k.w)
  let C := l.b-k.b
  let D := l.v-k.v
  decide (B≠0 ∧ A*(old j).1+B*(old j).2=0 ∨ A*D≠B*C ∨ B=0 ∧ A≠0)

set_option maxHeartbeats 800000 in
theorem tests : ∀ a b : Fin 8, a.val<b.val → test a.val b.val = true := by decide

theorem solve {A B C D t u r : Int} (hs : 0<s)
    (p : A*s+B*r=0) (q : C*s+D*r=0)
    (h : B≠0 ∧ A*t+B*u=0 ∨ A*D≠B*C ∨ B=0 ∧ A≠0) : t*r=u*s := by
  rcases h with ⟨b,z⟩|d|⟨b,a⟩
  · apply Int.eq_of_mul_eq_mul_left b
    have h₁ := congrArg (fun y => y*t) p
    have h₂ := congrArg (fun y => y*s) z
    simp only [Int.add_mul,Int.zero_mul,Int.mul_assoc,Int.mul_comm s t,
      Int.mul_comm r t] at h₁ h₂
    omega
  · exfalso
    apply d
    apply Int.eq_of_mul_eq_mul_right (show s≠0 by omega)
    have h₁ := congrArg (fun y => y*D) p
    have h₂ := congrArg (fun y => y*B) q
    simp only [Int.add_mul,Int.zero_mul,Int.mul_assoc,Int.mul_comm s D,
      Int.mul_comm r D,Int.mul_comm s B,Int.mul_comm r B,Int.mul_left_comm C B,
      Int.mul_left_comm D B] at h₁ h₂ ⊢
    omega
  · rw [b,Int.zero_mul,Int.add_zero] at p
    exact False.elim (a (Int.eq_of_mul_eq_mul_right (show s≠0 by omega)
      (by rw [p,Int.zero_mul])))

theorem crossing (hs : 0<s) (p : i<j) (q : j<8)
    (a : onLine s x i) (b : onLine s x j) : oldCharge s x.r j := by
  have h := tests ⟨i,by omega⟩ ⟨j,q⟩ p
  simp only [test,decide_eq_true_eq] at h
  unfold onLine at a b
  unfold oldCharge
  apply solve hs _ _ h <;> simp only [Int.sub_mul,Int.add_mul] <;> omega

theorem uniqueCharge (q : j<8) (a : oldCharge s x.r j)
    (b : oldCharge s y.r j) : x.r = y.r := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [oldCharge,old] at a b <;> omega

def two (s : Int) (rows : List Row) (n : Nat) : Prop :=
  ∀ j, j<n → ∃ x ∈ rows, ∃ y ∈ rows, onLine s x j ∧ onLine s y j ∧ x.r≠y.r

theorem remove {rows : List Row} {n : Nat} (h : two s rows n)
    (off : ∀ i, i<n → ¬onLine s x i) : two s (rows.erase x) n := by
  intro j hj
  obtain ⟨a,ha,b,hb,A,B,d⟩ := h j hj
  have u : a≠x := by intro e; subst a; exact off j hj A
  have v : b≠x := by intro e; subst b; exact off j hj B
  exact ⟨a,(List.mem_erase_of_ne u).mpr ha,b,(List.mem_erase_of_ne v).mpr hb,A,B,d⟩

theorem lineCount (hs : 0<s) (n : Nat) (hn : n<8) (rows : List Row)
    (h : two s rows (n+1)) : n+2 ≤ rows.length := by
  induction n generalizing rows with
  | zero =>
    obtain ⟨a,ha,b,hb,_,_,d⟩ := h 0 (by omega)
    have ne : b≠a := by intro e; subst b; exact d rfl
    have k := List.length_pos_of_mem ((List.mem_erase_of_ne ne).mpr hb)
    rw [List.length_erase_of_mem ha] at k
    omega
  | succ n ih =>
    obtain ⟨a,ha,b,hb,A,B,d⟩ := h (n+1) (by omega)
    have fresh : ∃ z ∈ rows, onLine s z (n+1) ∧ ¬oldCharge s z.r (n+1) := by
      by_cases ca : oldCharge s a.r (n+1)
      · exact ⟨b,hb,B,fun cb => d (uniqueCharge hn ca cb)⟩
      · exact ⟨a,ha,A,ca⟩
    obtain ⟨z,hz,Z,cz⟩ := fresh
    have prev : two s rows (n+1) := fun j hj => h j (by omega)
    have k := ih (by omega) (rows.erase z)
      (remove prev (fun i hi e => cz (crossing hs hi hn e Z)))
    rw [List.length_erase_of_mem hz] at k
    omega

theorem eleven (hs : 0<s) (rows : List Row) (h : two s rows 8)
    (a : x∈rows) (b : y∈rows) (u : x.r=s) (v : 3*y.r=5*s)
    (left : ∀ i, i<8 → ¬onLine s x i)
    (right : ∀ i, i<8 → ¬onLine s y i) : 11 ≤ rows.length := by
  have d : y≠x := by intro e; subst y; omega
  have m := (List.mem_erase_of_ne d).mpr b
  have k := lineCount hs 7 (by decide) _ (remove (remove h left) right)
  rw [List.length_erase_of_mem m,List.length_erase_of_mem a] at k
  omega

#print axioms tests
#print axioms solve
#print axioms crossing
#print axioms uniqueCharge
#print axioms remove
#print axioms lineCount
#print axioms eleven
end CycleBasis
end TripleSearch

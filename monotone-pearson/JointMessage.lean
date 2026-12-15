import JointSlide
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def put (p : Nat) (s : Seq) (h : Hit) := storeAt h.t (Trains.expand p s h.word)
def packed (p : Nat) (s : Seq) : List Hit → Seq
  | [] => fun _ => 0
  | h::hs => fun j => put p s h j+packed p s hs j

def Sparse (m : Nat) (l : List Hit) :=
  l.Pairwise (fun a b => a.t+m≤b.t)

def AllowedBits (p : Nat) (l : List Hit) :=
  ∀ h ∈ l, ∀ j, j<p → h.word j=1 ∨ h.word j= -1

theorem early (p : Nat) (s : Seq) (hs : List Hit) (j : Nat)
    (lt : ∀ h ∈ hs, j<h.t) : packed p s hs j=0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change storeAt h.t (Trains.expand p s h.word) j+packed p s hs j=0
    rw [storeAt,if_pos (lt h (by simp)),Int.zero_add]
    exact ih (fun a ha => lt a (by simp [ha]))

theorem ternary (n p : Nat) (s : Seq) (l : List Hit) (pos : 0<p)
    (ok : Trains.signs s n) (sep : Sparse (n*p) l) (bits : AllowedBits p l)
    (j : Nat) :
    let z := packed p s l j
    z=0 ∨ z=1 ∨ z= -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons h hs ih =>
    obtain ⟨g,t⟩ := List.pairwise_cons.mp sep
    have rest := ih t (fun y hy => bits y (by simp [hy]))
    dsimp only [packed,put,storeAt]
    by_cases small : j<h.t
    · rw [if_pos small,Int.zero_add];exact rest
    rw [if_neg small]
    by_cases large : h.t+n*p≤j
    · rw [trainEnd s h.word n p pos ok _ (by omega),Int.zero_add];exact rest
    rw [early p s hs j (fun a ha => Nat.lt_of_lt_of_le (by omega) (g a ha)),Int.add_zero]
    have u : (j-h.t)/p<n := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have v := bits h (by simp) ((j-h.t)%p) (Nat.mod_lt _ pos)
    rw [Trains.expand]
    rcases ok.1 _ u with a|a <;> rcases v with b|b <;> rw [a,b] <;> decide

theorem read (n p i : Nat) (s y : Seq) (l : List Hit) :
    product (packed p s l) (Trains.expand p s y) (n*p) i =
    (l.map (output n p i s y)).sum := by
  induction l with
  | nil => simp [product,packed,Carrier.flat]
  | cons h hs ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [product,packed,put,Int.mul_add,Carrier.add,output]

#print axioms early
#print axioms ternary
#print axioms read
end TripleSearch.Joint

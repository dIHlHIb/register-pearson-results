import Width
import Bands
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

theorem leastNat (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ d, P d ∧ ∀ e, P e → d≤e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : ∃ e, P e ∧ e<n
    · obtain ⟨e,p,l⟩ := z;exact ih e l p
    exact ⟨n,h,fun e p => Nat.le_of_not_gt (fun u => z ⟨e,p,u⟩)⟩

def Pair (s : List (Gate w)) (k d : Nat) (q : Fin w) :=
  ∃ x y c, Reach s q x y ∧ Reach s q c d ∧ x≤k

theorem floorExists (s : List (Gate w)) (k : Nat) :
    ∃ d, (∃ q, Pair s k d q) ∧ ∀ e, (∃ q, Pair s k e q) → d≤e := by
  obtain ⟨q,p⟩ := (edges s).1
  exact leastNat _ s.length ⟨q,_,_,_,p,p,by omega⟩

noncomputable def floorZ (s : List (Gate w)) (k : Nat) :=
  Classical.choose (floorExists s k)

theorem attain (s : List (Gate w)) (k : Nat) : ∃ q, Pair s k (floorZ s k) q :=
  (Classical.choose_spec (floorExists s k)).1

theorem minimum {q : Fin w} (e : Pair s k a q) : floorZ s k ≤ a :=
  (Classical.choose_spec (floorExists s k)).2 a ⟨q,e⟩

theorem lastZero (s : List (Gate w)) : floorZ s s.length=0 := by
  obtain ⟨q,p⟩ := (edges s).2
  have := minimum (s:=s) (k:=s.length) (q:=q) (a:=0) ⟨_,_,_,p,p,by omega⟩
  omega

theorem child (g : Gate w) (s : List (Gate w)) (k : Nat) :
    floorZ (g::s) k ≤ floorZ s k + 1 ∧ floorZ (g::s) (k+1) ≤ floorZ s k := by
  obtain ⟨q,x,y,c,p,r,e⟩ := attain s k
  exact ⟨minimum (q:=g q false) ⟨_,_,_,.zero p,.zero r,e⟩,
    minimum (q:=g q true) ⟨_,_,_,.one p,.one r,by omega⟩⟩

def Drop (s : List (Gate w)) (k : Nat) := floorZ s (k+1) < floorZ s k
def Stop (s : List (Gate w)) (k : Nat) := Drop s k ∨ k=s.length

theorem different {q : Fin w} (p : Pair s i (floorZ s i) q)
    (r : Pair s j (floorZ s j) q) (u : Stop s i) (l : i<j) (b : j≤s.length) : False := by
  obtain ⟨x,y,c,f,_,h⟩ := p
  obtain ⟨_,_,_,_,z,_⟩ := r
  obtain ⟨p,_,_,_,d,c',v⟩ := attain s (i+1)
  have := minimum (s:=s) (q:=p) (k:=j) (a:=floorZ s (i+1)) ⟨_,_,_,d,c',by omega⟩
  have := minimum (s:=s) (q:=q) (k:=i) (a:=floorZ s j) ⟨_,_,_,f,z,h⟩
  unfold Stop Drop at u;omega

theorem stops (s : List (Gate w)) : cnt s.length (Drop s) + 1 ≤ used s := by
  have b : cnt (s.length+1) (Stop s) ≤ used s := by
    let q (k) := Classical.choose (attain s k)
    have p (k) : Pair s k (floorZ s k) (q k) := Classical.choose_spec (attain s k)
    apply mapCnt (fun k => (q k).val)
    · intro k _ _
      obtain ⟨_,_,_,f,_,_⟩ := p k
      exact ⟨(q k).isLt,q k,_,_,rfl,f⟩
    intro i j a b u v e
    have pi := p i
    rw [show q i=q j from Fin.ext e] at pi
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact (different pi (p j) u l (by omega)).elim
    · exact l
    exact (different (p j) pi v l (by omega)).elim
  rw [cnt,if_pos (show Stop s s.length from .inr rfl)] at b
  have u := sumLE (n:=s.length) (P:=Drop s) (Q:=Stop s) (fun _ _ e => .inl e)
  omega

theorem amortized (g : Gate w) (s : List (Gate w)) (n : Nat) :
    total (floorZ (g::s)) n ≤ total (floorZ s) n + cnt n (Drop (g::s)) := by
  induction n with
  | zero => simp [cnt,total]
  | succ n ih =>
    rw [total,total,cnt]
    have := child g s n
    unfold Drop at *
    split <;> omega

theorem envelope (s : List (Gate w)) :
    s.length+1+total (floorZ s) (s.length+1) ≤ size s := by
  have d (u : List (Gate w)) : total (floorZ u) (u.length+1) = total (floorZ u) u.length := by
    rw [total,lastZero,Nat.add_zero]
  induction s with
  | nil => rw [d,sizeEmpty];exact Nat.le_refl _
  | cons g s ih =>
    have c := amortized g s (s.length+1)
    have r := stops (g::s)
    rw [d,List.length_cons,size];rw [List.length_cons] at r;omega

#print axioms envelope
end GridCost

import BitSwitch
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


open Pulses
def hits (m : Nat → Bool) (n : Nat) :=
  VariationBudget.total (fun i => if m i then 1 else 0) n

theorem sumHits (m : Nat → Bool) (n : Nat) :
    (hits m n:Int)=total n (fun k => one (m k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold hits at *
    rw [VariationBudget.total,total,Int.natCast_add,ih,one]
    split <;> rfl

theorem blank (m : Nat → Bool) (h : ∀ i, i<n → m i≠true) : hits m n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold hits at *
    rw [VariationBudget.total,if_neg (h _ (by omega)),ih (fun i hi => h _ (by omega))]

theorem outer (m : Nat → Bool) (n : Nat) :
    hits m n=0 ∨ ∃ l r, l≤r ∧ r<n ∧ m l=true ∧ m r=true ∧
      hits m n=hits (fun i => m (l+i)) (r+1-l) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    by_cases z : m n=true
    · obtain ⟨l,le,h,early⟩ : ∃ l, l≤n ∧ m l=true ∧ ∀ j, j<l → m j≠true := by
        clear ih
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases t : ∃ j, j<n ∧ m j=true
          · obtain ⟨j,a,b⟩ := t
            obtain ⟨l,s,u,v⟩ := ih j a b
            exact ⟨l,by omega,u,v⟩
          exact ⟨n,by omega,z,fun j h e => t ⟨_,h,e⟩⟩
      right; refine ⟨l,n,le,by omega,h,z,?_⟩
      have b := blank m early
      unfold hits at *
      have e := ScaleWindow.split (fun i => if m i then 1 else 0) l (n+1-l)
      rw [Nat.add_sub_of_le (by omega),b,Nat.zero_add] at e
      exact e
    have b : hits m (n+1)=hits m n := by unfold hits; rw [VariationBudget.total,if_neg z,Nat.add_zero]
    rw [b]
    rcases ih with u|⟨l,r,t,w,p,q,e⟩
    · exact .inl u
    exact .inr ⟨l,r,t,by omega,p,q,e⟩

theorem countCover (m : Nat → Nat → Bool) (s : Nat → Bool)
    (cover : ∀ k, k<n → s k≠s (k+1) → ∃ j, j<i ∧ m j k=true) :
    switches n s≤VariationBudget.total (fun j => hits (m j) n) i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have old := ih (fun k h => cover _ (by omega))
    have step (i : Nat) :
        VariationBudget.total (fun j => hits (m j) (n+1)) i =
        VariationBudget.total (fun j => hits (m j) n) i+
          VariationBudget.total (fun j => if m j n then 1 else 0) i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [VariationBudget.total.eq_2,ih]
        unfold hits
        simp only [VariationBudget.total.eq_2]
        omega
    rw [step,switches]
    apply Nat.add_le_add old
    unfold jump; split
    · omega
    rename_i e
    obtain ⟨j,h,mj⟩ := cover n (by omega) e
    clear old cover ih
    induction i with
    | zero => omega
    | succ i ih =>
      rw [VariationBudget.total]
      by_cases t : j=i
      · subst j; rw [if_pos mj]; omega
      have := ih (by omega)
      omega
#print axioms countCover


def charged (W : Nat) (x y : Seq) (G : Int) (i k : Nat) : Bool :=
  decide (varAt W x k≤4*level W i ∧ varAt W x (k+1)≤4*level W i ∧
    (W:Int)*cov W y y*(2^i*2^i)≤4*(G*G)*sq (forward (prodAt W x y)) k)

theorem chargedIff : charged W x y G i k=true ↔
    varAt W x k≤4*level W i ∧ varAt W x (k+1)≤4*level W i ∧
    Pays W i (cov W y y) G (forward (prodAt W x y) k) := by
  unfold charged; exact decide_eq_true_iff

theorem atShift (x : Seq) (i j : Nat) : shift (shift x i) j=shift x (i+j) := by
  funext k; simp [shift,Nat.add_assoc]

theorem move (W : Nat) (x y : Seq) (i j : Nat) :
    forward (prodAt W (shift x i) y) j=forward (prodAt W x y) (i+j) := by
  simp only [prodAt,forward,atShift,Nat.add_assoc]

structure Slice (W i a : Nat) (G : Int) (y : Seq) (u : Nat) where
  z : Seq
  m : Nat
  s : Nat → Bool
  short : m+m≤W
  lo : varAt W z 0≤4*level W i
  hi : varAt W z m≤4*level W i
  amp : ∀ j, j<m+W → mag (z j)≤2^a
  paid : ∀ k, k<m → s k=true → Pays W i (cov W y y) G (forward (prodAt W z y) k)
  eq : (u:Int)=total m (fun k => one (s k))

theorem crop {a : Nat} (x y : Seq) (G : Int) (i : Nat) (short : n+n≤W)
    (cap : ∀ j, j<n+W → mag (x j)≤2^a) :
    ∃ v : Slice W i a G y (hits (charged W x y G i) n),
      mass (v.m+W-1) (forward v.z)≤mass (n+W-1) (forward x) := by
  rcases outer (charged W x y G i) n with eq|⟨l,r,b,h,t,u,e⟩
  · have p : 0≤level W i := by
      have a : 0<(2:Int)^i := Int.pow_pos (by decide)
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have zero : varAt W (fun _ => 0) 0=0 := by
      unfold varAt cov shift; simp [Carrier.flat]
    refine ⟨⟨fun _ => 0,0,fun _ => false,by omega,by rw [zero]; omega,by rw [zero]; omega,
      ?_,by intro k h; omega,by rw [eq]; rfl⟩,?_⟩
    · intro _ _
      have p : 0<(2:Int)^a := Int.pow_pos (by decide)
      simp [mag]; omega
    change mass (0+W-1) (forward (fun _ => 0))≤_
    have t : mass (0+W-1) (forward (fun _ => 0))=0 := by simp [mass,forward,mag,Carrier.flat]
    rw [t]; exact nonneg _ _ (fun _ _ => nn _)
  refine ⟨⟨shift x l,r+1-l,fun k => charged W x y G i (l+k),by omega,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [varAt,atShift,Nat.add_zero]
    exact (chargedIff.mp t).1
  · rw [varAt,atShift,Nat.add_sub_of_le (by omega)]
    exact (chargedIff.mp u).2.1
  · intro j hj; exact cap (l+j) (by omega)
  · intro k _ g
    rw [move]
    exact (chargedIff.mp g).2.2
  · rw [e,sumHits]
  change mass (r+1-l+W-1) (forward (shift x l))≤_
  have z : forward (shift x l)=shift (forward x) l := by funext i; simp [forward,shift,Nat.add_assoc]
  rw [z]
  exact massPart _ (by omega)
#print axioms crop

end PatternBound.Bounded

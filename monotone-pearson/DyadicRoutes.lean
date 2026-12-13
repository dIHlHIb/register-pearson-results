import DyadicNoise
import DyadicHash

/-! A parent consists of two diagonals. Splitting both input buckets
    by parity yields eight routes, with a missing negative diagonal
    represented by a zero mask. -/
namespace DyadicRoutes
open DyadicNoise
open BucketTail (Event fee)

abbrev Route := Nat × Nat × Nat
abbrev Query := Nat → Nat → Nat → Bool

def routes : List Route := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),
  (1,0,0),(1,0,1),(1,1,0),(1,1,1)]

def direct : Query := fun x y t => decide (x+y=t)

/-- Skip the carry slot when the truncation factor equals one. -/
def hashed (a D M : Nat) : Query := fun x y t =>
  let u := DyadicHash.H a D M x+DyadicHash.H a D M y
  let v := DyadicHash.H a D M t
  decide (u%M=v ∨ (D≠1 ∧ (u+1)%M=v))

def probe (h k : Nat) (f : Query) (q : Route) : Mask := fun i j =>
  decide (q.1≤k/(2*h) ∧ i/h%2=q.2.1 ∧ j/h%2=q.2.2) &&
    f (i/(2*h)) (j/(2*h)) (k/(2*h)-q.1)

def selected (h k : Nat) (q : Route) :=
  let z := 2-2*q.1+q.2.1+q.2.2
  decide (k/h%2<z ∧ z≤k/h%2+2)

def corr (h k : Nat) : Route :=
  let bit := 1-k/h%2
  (bit,bit,bit)

def all (_ : Route) := true

def cost (h k : Nat) (xs ys : List Event) (f : Query) (s : Route → Bool) :=
  (routes.map (fun q => if s q then mass xs ys (probe h k f q) else 0)).sum

theorem cover (a D M : Nat) (dp : 0<D) (x y t : Nat) :
    direct x y t=true → hashed a D M x y t=true := by
  simp only [direct,hashed,decide_eq_true_eq]
  intro eq
  subst t
  by_cases one : D=1
  · left
    simp only [DyadicHash.H,one,Nat.div_one,Nat.mul_add,Nat.add_mod_mod,Nat.mod_add_mod]
  · rcases DyadicHash.always dp a M x y with hit|hit
    · exact Or.inl hit
    · exact Or.inr ⟨one,hit⟩

private theorem labels (q : Route) :
    q ∈ routes ↔ q.1≤1 ∧ q.2.1≤1 ∧ q.2.2≤1 := by
  obtain ⟨d,b,c⟩ := q
  simp [routes]
  omega

def slot (h k i j : Nat) : Route :=
  (if i/(2*h)+j/(2*h)=k/(2*h) then 0 else 1,i/h%2,j/h%2)

private theorem slotLive (h k i j : Nat) : slot h k i j ∈ routes := by
  rw [labels]
  simp only [slot]
  split <;> omega

private theorem exactRoute (h k i j : Nat) (q : Route) (live : q∈routes) :
    probe h k direct q i j=true ↔ fee (2*h) k i j=1 ∧ slot h k i j=q := by
  obtain ⟨d,b,c⟩ := q
  rw [labels] at live
  simp only [probe,direct,Bool.and_eq_true,decide_eq_true_eq,fee,slot,Prod.mk.injEq] at *
  generalize i/(2*h)=x, j/(2*h)=y, k/(2*h)=t
  split <;> split <;> omega

private theorem hitFine (h k i j : Nat) :
    fee h k i j=1 ↔ fee (2*h) k i j=1 ∧ selected h k (slot h k i j)=true := by
  have a := DyadicStep.halves h i
  have b := DyadicStep.halves h j
  have c := DyadicStep.halves h k
  simp only [fee,selected,slot,decide_eq_true_eq]
  split <;> split <;> split <;> omega

private theorem mapAdd {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun i => f i+g i)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem interchange {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map (fun i => (m.map (f i)).sum)).sum=(m.map (fun j => (l.map (fun i => f i j)).sum)).sum := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons j m ih => simpa using ih
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [mapAdd]

private theorem singleSlot (l : List Route) (q : Route) (f : Route → Nat)
    (nd : l.Nodup) (cover : ∀ p ∈ l, p≠q → f p=0) :
    (l.map f).sum=if q∈l then f q else 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih unique (fun r hr => cover r (by simp [hr]))]
    by_cases eq : p=q
    · subst p; simp [off]
    · rw [cover _ (by simp) eq]
      simp [Ne.symm eq]

def term (h k : Nat) (s : Route → Bool) (q : Route) (x y : Event) :=
  if s q=true ∧ probe h k direct q x.1 y.1=true then (x.2*y.2).natAbs else 0

private theorem single (h k : Nat) (s : Route → Bool) (x y : Event) :
    (routes.map (fun q => term h k s q x y)).sum =
      if fee (2*h) k x.1 y.1=1 ∧ s (slot h k x.1 y.1)=true then (x.2*y.2).natAbs else 0 := by
  let z := slot h k x.1 y.1
  have live : z∈routes := slotLive .. 
  rw [singleSlot _ z _ (by decide) (by
    intro p hp ne
    simp only [term,exactRoute _ _ _ _ _ hp]
    exact if_neg (by intro c; exact ne c.2.2.symm)),if_pos live]
  simp only [term,exactRoute _ _ _ _ _ live,z,and_true,true_and,and_comm]

theorem account (h k : Nat) (xs ys : List Event) (s : Route → Bool) :
    cost h k xs ys direct s=
      (xs.map (fun x => (ys.map (fun y => if fee (2*h) k x.1 y.1=1 ∧
        s (slot h k x.1 y.1)=true then (x.2*y.2).natAbs else 0)).sum)).sum := by
  have row (q : Route) :
      (if s q then mass xs ys (probe h k direct q) else 0)=
        (xs.map (fun x => (ys.map (term h k s q x)).sum)).sum := by
    unfold term
    by_cases active : s q=true
    · simp only [mass,term,active,true_and,if_true]
    · have zero (l : List Event) : (l.map (fun _ => 0: Event → Nat)).sum=0 := by
        induction l with
        | nil => rfl
        | cons x l ih => simpa using ih
      simp only [active,Bool.false_eq_true,false_and,if_false,zero]
  unfold cost
  simp only [row]
  rw [interchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [interchange]
  exact congrArg List.sum (List.map_congr_left (fun y _ => single h k s x y))

theorem parent (h k : Nat) (xs ys : List Event) :
    cost h k xs ys direct all=BucketTail.mass (2*h) k xs ys := by
  rw [account]
  unfold BucketTail.mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  unfold fee all
  split <;> simp [Int.natAbs_mul]

theorem child (h k : Nat) (xs ys : List Event) :
    cost h k xs ys direct (selected h k)=BucketTail.mass h k xs ys := by
  rw [account]
  unfold BucketTail.mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [←hitFine]
  unfold fee
  split <;> simp [Int.natAbs_mul]

theorem correctionRoute (h k : Nat) :
    probe h k direct (corr h k)=exactMask h k := by
  funext i j
  have a := DyadicStep.halves h i
  have b := DyadicStep.halves h j
  have c := DyadicStep.halves h k
  apply Bool.eq_iff_iff.mpr
  simp only [probe,corr,direct,exactMask,Bool.and_eq_true,decide_eq_true_eq]
  generalize i/(2*h)=x, j/(2*h)=y, k/(2*h)=t at *
  omega

def majorant (f : Query) := ∀ i j t, direct i j t=true → f i j t=true

theorem probeLe {f : Query} (ok : majorant f) (h k : Nat) (q : Route) (i j : Nat) :
    probe h k direct q i j=true → probe h k f q i j=true := by
  simp only [probe,Bool.and_eq_true]
  exact fun z => ⟨z.1,ok _ _ _ z.2⟩

private theorem sumPart (l : List Route) (s : Route → Bool) (u v : Route → Nat)
    (inc : ∀ q, u q≤v q) :
    (l.map u).sum≤(l.map v).sum ∧
    (l.map (fun q => if s q then u q else 0)).sum ≤
      (l.map (fun q => if s q then v q else 0)).sum ∧
    (l.map (fun q => if s q then v q else 0)).sum-
      (l.map (fun q => if s q then u q else 0)).sum ≤
      (l.map v).sum-(l.map u).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have := inc q
    simp only [List.map_cons,List.sum_cons]
    split <;> omega

private theorem subset {f : Query} (ok : majorant f) (h k : Nat) (xs ys : List Event)
    (s : Route → Bool) :
    let m := BucketTail.mass (2*h) k xs ys
    let u := cost h k xs ys f all
    let b := cost h k xs ys direct s
    let c := cost h k xs ys f s
    m≤u ∧ b≤c ∧ c-b≤u-m := by
  intro m u b c
  have e := sumPart routes s (fun q => mass xs ys (probe h k direct q))
    (fun q => mass xs ys (probe h k f q)) (fun q =>
      (pollution 1 0 xs ys _ _ (by decide) (probeLe ok h k q)).1)
  unfold m u
  rw [←parent]
  exact e

private theorem oneCost (h k : Nat) (xs ys : List Event) (f : Query) :
    cost h k xs ys f (fun q => decide (q=corr h k))=
      mass xs ys (probe h k f (corr h k)) := by
  have live : corr h k∈routes := by
    rw [labels]
    simp only [corr]; omega
  unfold cost
  rw [singleSlot _ (corr h k) _ (by decide) (by
    intro q _ ne
    simp only [decide_eq_true_eq,if_neg ne]),if_pos live]
  simp

/-- Deterministic lookup certificate. The returned upper mass, clamped
    lower mass and signed correction all use the same measured slack. -/
theorem lookup (h k : Nat) (xs ys : List Event) (f : Query) (hp : 0<h)
    (ok : majorant f) (lb : Nat) (low : lb≤BucketTail.mass (2*h) k xs ys) :
    let total := cost h k xs ys f all
    let slack := total-lb
    let c := cost h k xs ys f (selected h k)
    let w := BucketTail.mass h k xs ys
    let z := orient h k (estimate h k xs ys (probe h k f (corr h k)))
    lb≤total ∧ c-slack≤w ∧ w≤c ∧
      (BucketTail.weighted (BucketTail.approx h k) xs ys-
        (BucketTail.weighted (BucketTail.approx (2*h) k) xs ys+z)).natAbs ≤
        slack*(2*h)^3 := by
  intro total slack c w z
  have cut := subset ok h k xs ys (selected h k)
  dsimp only at cut
  rw [child] at cut
  obtain ⟨top,upper,le⟩ := cut
  have one := subset ok h k xs ys (fun q => decide (q=corr h k))
  dsimp only at one
  rw [oneCost,oneCost,correctionRoute] at one
  have sup := probeLe ok h k (corr h k)
  rw [correctionRoute] at sup
  have err := certified h k xs ys _ hp sup low top one.2.2
  exact ⟨Nat.le_trans low top,(propagate low top upper le).1,upper,err.2.2⟩

theorem hashLookup (h k a D M : Nat) (xs ys : List Event) (hp : 0<h) (dp : 0<D)
    (lb : Nat) (low : lb≤BucketTail.mass (2*h) k xs ys) :
    let f := hashed a D M
    let total := cost h k xs ys f all
    let slack := total-lb
    let c := cost h k xs ys f (selected h k)
    let w := BucketTail.mass h k xs ys
    let z := orient h k (estimate h k xs ys (probe h k f (corr h k)))
    lb≤total ∧ c-slack≤w ∧ w≤c ∧
      (BucketTail.weighted (BucketTail.approx h k) xs ys-
        (BucketTail.weighted (BucketTail.approx (2*h) k) xs ys+z)).natAbs ≤
        slack*(2*h)^3 :=
  lookup _ _ _ _ _ hp (cover a D M dp) lb low

#print axioms correctionRoute
#print axioms lookup
#print axioms hashLookup
#print axioms cover
#print axioms parent
#print axioms child
end DyadicRoutes

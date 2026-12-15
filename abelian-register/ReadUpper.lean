import ReadLower
import GridCircuit
namespace Slope.Grid
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G} {e : Code G} {dec : G → Nat}
  {n i j x y k m h r D : Nat}
variable {b : Mask} {f : Nat → G}


/-- A budget for the state space and for the static support of the output. -/
def CanRead (M D L : Nat) : Prop :=
  ∃ (G : Type) (s : Group G) (e : Code G) (dec : G → Nat) (b : Nat → Mask),
    s.elems.length≤M ∧ Register.Works 256 255 D e dec ∧ Reads 256 b e dec ∧ reads b 256≤L

theorem byLocal {z : Nat → Mask} (p : ∀ i, i<n → LocalBits (z i) (e i)) :
    Reads n z e dec := by
  intro x y hx hy h
  apply congrArg dec
  unfold msg
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accum,accum,p n (by omega) _ _ (hx n (by omega)) (hy n (by omega)) (h n (by omega))]
    rw [ih (fun i v => p i (by omega)) (fun i v => hx i (by omega))
      (fun i v => hy i (by omega)) (fun i v => h i (by omega))]

theorem realize {z : Nat → Mask} {f : Nat → Nat → Nat} {g : Nat → Nat}
    (pos : 0<m) (ok : DetUpper.Works 256 255 D m f g)
    (p : ∀ i, i<256 → LocalBits (z i) (f i)) (lim : reads z 256≤k) : CanRead m D k := by
  letI : NeZero m := ⟨Nat.ne_of_gt pos⟩
  letI : Group (Fin m) := RegisterBridge.cyclicGroup m
  refine ⟨Fin m,inferInstance,fun i x => Fin.ofNat' m (f i x),fun x => g x.val,z,
    Nat.le_of_eq (RegisterBridge.order m),?_,byLocal ?_,lim⟩
  · intro x hx
    dsimp only [msg]
    rw [Register.coincide]
    have eq := RegisterBridge.accum_val m 256 (fun i => f i (x i))
    dsimp only at eq
    erw [eq]
    exact ok x hx
  intro i hi x y hx hy h
  exact congrArg (Fin.ofNat' m) (p i hi _ _ hx hy h)

def tap (a i : Nat) : Mask := fun j => decide (i<a ∨ 5≤j)

theorem readCost {a : Nat} (len : a+k=256) : reads (tap a) 256=8*a+3*k := by
  have eq : (fun i => costBits (tap a i))=(fun i => if i<a then 8 else 3) := by
    funext i
    by_cases p : i<a
    · simp only [costBits,tap,p,true_or,decide_true,if_true]
      decide
    simp only [costBits,tap,p,false_or,if_false]
    decide
  unfold reads
  rw [eq,←len,blockCount]
  omega

theorem agreeShift {a : Nat} (hx : x≤255) (hy : y≤255) (p : agree (tap a i) x y) :
    x/32=y/32 := by
  have h (j : Nat) (l : 5≤j) (r : j<8) := p j r (by simp [tap,l])
  have u := h 5 (by decide) (by decide)
  have v := h 6 (by decide) (by decide)
  have w := h 7 (by decide) (by decide)
  simp only [bit, show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at u v w
  omega

theorem agreeFull {a : Nat} (hi : i<a) (hx : x≤255) (hy : y≤255) (p : agree (tap a i) x y) :
    x=y := by
  have := agreeShift hx hy p
  have h (j : Nat) (r : j<8) := p j r (by simp [tap,hi])
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  have w := h 2 (by decide)
  have s := h 3 (by decide)
  have t := h 4 (by decide)
  simp only [bit,show 2^0=1 by decide,show 2^1=2 by decide,show 2^2=4 by decide,
    show 2^3=8 by decide,show 2^4=16 by decide] at u v w s t
  omega


theorem shiftBits (space : 1793≤m) (pay : 768≤n) : CanRead m 3968 n := by
  apply realize (z:=tap 0) (by omega)
    (DetUpper.padded_protocol 256 255 3968 256 32 (by decide) (by decide)
      (by decide) m (by omega))
  · intro i hi x y hx hy p
    simp only [DetUpper.code,if_pos hi]
    exact agreeShift hx hy p
  rw [readCost (k:=256) (by decide)]
  omega

theorem mixedBits (space : m+k=2049) (few : k<32) (pay : 2048≤n+5*k) :
    CanRead m (3584+12*k) n := by
  let a := 256-k
  have len : a+k=256 := by omega
  apply realize (z:=tap a) (by omega) (GridCircuit.mixed len (by omega))
  · intro i _ x y hx hy p
    rw [(GridCircuit.lanes a i _ hx).1,(GridCircuit.lanes a i _ hy).1]
    split
    · rename_i hi
      rw [agreeFull hi hx hy p]
    exact agreeShift hx hy p
  rw [readCost len]
  omega

theorem plateauSupport (lo : 1793≤m) (hi : m≤2017) : CanRead m 3968 n ↔ 768≤n := by
  constructor
  · rintro ⟨G,s,e,dec,z,c,w,a,p⟩
    exact Nat.le_trans (readPlateau w a (Nat.le_trans c hi)) p
  exact shiftBits lo

theorem slopeSupport (size : m+k=2049) (few : k<32) :
    CanRead m (3584+12*k) n ↔ 2048≤n+5*k := by
  constructor
  · rintro ⟨G,s,e,dec,z,c,w,a,p⟩
    have f : Register.Feasible 256 255 (3584+12*k) s.elems.length := ⟨G,s,rfl,e,dec,w⟩
    have := converse f (by decide)
    by_cases zero : k=0
    · subst k
      have := readTop w a (by omega)
      omega
    have := readSloped w a (by omega) few (by omega)
    omega
  exact mixedBits size few

theorem jump : CanRead 2017 3968 768 ∧
    (∀ n, CanRead 2018 3956 n ↔ 1893≤n) ∧ (∀ n, CanRead 2048 3596 n ↔ 2043≤n) := by
  refine ⟨shiftBits (by decide) (by decide),fun n => ?_,fun n => ?_⟩
  · rw [slopeSupport (m:=2018) (k:=31) (n:=n) (by decide) (by decide)]
    omega
  rw [slopeSupport (m:=2048) (k:=1) (n:=n) (by decide) (by decide)]
  omega

#print axioms plateauSupport
#print axioms slopeSupport
#print axioms jump

end Slope.Grid

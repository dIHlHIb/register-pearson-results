import Placed

namespace Placed

private theorem addTotal (w : Nat) (f g : Wave) :
    TentLoss.total w (fun i => f i+g i) = TentLoss.total w f+TentLoss.total w g := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [TentLoss.total,ih]; omega

private theorem zeroTotal (w : Nat) : TentLoss.total w (fun _ => (0:Int))=0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [TentLoss.total,ih]

theorem plusGood {w a b : Nat} {f g : Wave} (hf : Good w a f) (hg : Good w b g)
    (sep : ∀ i, f i*g i=0) : Good w (a+b) (plus f g) := by
  obtain ⟨f0,f1,f2⟩ := hf
  obtain ⟨g0,g1,g2⟩ := hg
  refine ⟨?_,?_,?_⟩
  · change TentLoss.total w (fun i => f i+g i)=0
    rw [addTotal,f0,g0,Int.add_zero]
  · change TentLoss.total w (fun i => (i:Int)*(f i+g i))=0
    simp only [Int.mul_add,addTotal]
    change TentPacket.moment w f+TentPacket.moment w g=0
    rw [f1,g1,Int.add_zero]
  · have sq (i : Nat) : (f i+g i)*(f i+g i)=f i*f i+g i*g i := by
      simp only [Int.add_mul,Int.mul_add,Int.mul_comm (g i) (f i),sep,
        Int.add_zero,Int.zero_add]
    simp only [dot,plus,sq,addTotal,Int.natCast_add]
    change dot w f f+dot w g g=(a:Int)+(b:Int)
    rw [f2,g2]

theorem mixZero {α : Type} (xs : List α) (f : α → Wave) (k : Nat)
    (zero : ∀ i, i∈xs → f i k=0) : mix xs f k=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x k+mix xs f k=0
    rw [zero x (by simp),ih (fun i hi => zero i (by simp [hi])),Int.add_zero]

private theorem mulMix {α : Type} (xs : List α) (f : α → Wave) (z : Int) (k : Nat) :
    z*mix xs f k=mix xs (fun a i => z*f a i) k := by
  induction xs with
  | nil => exact Int.mul_zero _
  | cons x xs ih =>
    change z*(f x k+mix xs f k)=z*f x k+mix xs (fun a i => z*f a i) k
    rw [Int.mul_add,ih]

private theorem singleMix {α : Type} (xs : List α) (f : α → Wave) (a : α) (k : Nat)
    (nd : xs.Nodup) (ha : a∈xs) (zero : ∀ i, i∈xs → i≠a → f i k=0) :
    mix xs f k=f a k := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    change f x k+mix xs f k=f a k
    by_cases same : x=a
    · subst x
      have h := mixZero xs f k (fun i hi => zero i (by simp [hi]) (by
        intro h
        exact fresh (h ▸ hi)))
      rw [h,Int.add_zero]
    · have atail := (List.mem_cons.mp ha).resolve_left (Ne.symm same)
      rw [zero x (by simp) same,ih rest atail (fun i hi => zero i (by simp [hi])),
        Int.zero_add]

theorem mixGood {α : Type} (w : Nat) (xs : List α) (f : α → Wave) (e : α → Nat)
    (nd : xs.Nodup) (hf : ∀ a, a∈xs → Good w (e a) (f a))
    (sep : ∀ a, a∈xs → ∀ b, b∈xs → a≠b → ∀ i, f a i*f b i=0) :
    Good w (xs.map e).sum (mix xs f) := by
  induction xs with
  | nil =>
    change Good w 0 (fun _ => 0)
    simp [Good,dot,TentPacket.moment,zeroTotal]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have good := ih rest (fun a ha => hf a (by simp [ha]))
      (fun a ha b hb => sep a (by simp [ha]) b (by simp [hb]))
    apply plusGood (hf x (by simp)) good
    intro i
    rw [mulMix]
    apply mixZero
    intro b hb
    exact sep x (by simp) b (by simp [hb]) (by intro h; exact fresh (h ▸ hb)) i

theorem mixCross {α β : Type} (w : Nat) (xs : List α) (ys : List β)
    (f : α → Wave) (g : β → Wave) (a : α) (b : β)
    (nx : xs.Nodup) (ny : ys.Nodup) (ha : a∈xs) (hb : b∈ys)
    (sep : ∀ i, i∈xs → ∀ j, j∈ys → (i,j)≠(a,b) → ∀ k, f i k*g j k=0) :
    dot w (mix xs f) (mix ys g) = dot w (f a) (g b) := by
  unfold dot
  apply congrArg (TentLoss.total w)
  funext k
  rw [Int.mul_comm,mulMix,singleMix xs _ a k nx ha]
  · rw [Int.mul_comm,mulMix,singleMix ys _ b k ny hb]
    intro j hj ne
    exact sep a ha j hj (by intro h; exact ne (congrArg Prod.snd h)) k
  · intro i hi ne
    rw [Int.mul_comm,mulMix]
    apply mixZero
    intro j hj
    exact sep i hi j hj (by intro h; exact ne (congrArg Prod.fst h)) k

#print axioms plusGood
#print axioms mixGood
#print axioms mixCross
#print axioms mixZero
end Placed

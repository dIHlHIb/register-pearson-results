import SlopeLocal
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

def Compatible (a b : RowN N G) := ∀ x y, B a x → B b y → x+y=0 → x=0 ∧ y=0

theorem compatibleOfSafe {a b : RowN N G} (h : Safe [a,b]) : Compatible a b := by
  intro x y hx hy eq
  by_cases z : x=0
  · exact ⟨z,by rwa [z,zero_add] at eq⟩
  · by_cases zz : y=0
    · rw [zz,RegisterLower.rightZero] at eq
      exact ⟨eq,zz⟩
    · have t := Trail.take (a:=a) hx z (Trail.take (a:=b) hy zz Trail.nil)
      rw [RegisterLower.rightZero,eq] at t
      have := h _ t
      omega

theorem compatibleSwap {a b : RowN N G} (h : Compatible a b) : Compatible b a := by
  intro x y hx hy eq
  exact (h y x hy hx ((add_comm _ _).trans eq)).symm

private theorem pairSwap {a b : RowN N G} (h : Pair a b) : Pair b a := by
  have s : card (plus (B b) (B a))≤card (plus (B a) (B b)) := by
    apply UniqueSum.mono
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨y,x,hy,hx,add_comm _ _⟩
  unfold Pair at *
  omega

private theorem deltaNotZero {a : RowN N G} (ha : Regular a) {i j : Nat} (ij : i<j) (hj : j≤q a) :
    delta (sample a j) (sample a i)≠0 := by
  intro eq
  have h := (delta_eq _ _ _).mp eq
  rw [zero_add] at h
  exact (forward ha ij hj).2 h.symm

/-- An element from the second row cannot take an ordered sample of the first row backwards. -/
private theorem noBack {a b : RowN N G} (ha : Regular a) (ok : Compatible a b)
    {i j : Nat} (ij : i<j) (hj : j≤q a) {y : G} (hy : B b y) :
    sample a j+y≠sample a i := by
  intro eq
  let d := delta (sample a j) (sample a i)
  have z : d+y=0 := by
    apply cancelR _ _ (sample a i)
    rw [zero_add,add_assoc,add_comm y,←add_assoc,delta_spec]
    exact eq
  exact deltaNotZero ha ij hj (ok _ _ (forward ha ij hj).1 hy z).1

private theorem decomposeSum {a b : RowN N G} (ha : Regular a) (hb : Regular b)
    (ok : Compatible a b) (hp : Pair a b) (x : G) (hx : plus (B a) (B b) x) :
    (∃ i, i<q a ∧ x=sample a i) ∨ (∃ j, j≤q b ∧ x=sample a (q a)+sample b j) := by
  let v := fun i => if i<q a then sample a i else sample a (q a)+sample b (i-q a)
  have dist (i j : Nat) (ij : i<j) (hj : j<q a+q b+1) : v i≠v j := by
    by_cases top : j<q a
    · simpa [v,top,show i<q a by omega] using (forward ha ij (by omega)).2
    · by_cases start : i<q a
      · simp only [v,if_neg top,if_pos start]
        exact Ne.symm (noBack ha ok start (Nat.le_refl _) (sampleMem hb (by omega)))
      · simp only [v,if_neg top,if_neg start]
        intro eq
        exact (forward hb (show i-q a<j-q a by omega) (by omega)).2
          (RegisterLower.cancel _ _ _ eq)
  have inc (i : Nat) (hi : i<q a+q b+1) : plus (B a) (B b) (v i) := by
    by_cases top : i<q a
    · exact ⟨sample a i,0,sampleMem ha (by omega),Or.inl rfl,by simp [v,top,RegisterLower.rightZero]⟩
    · exact ⟨sample a (q a),sample b (i-q a),sampleMem ha (Nat.le_refl _),sampleMem hb (by omega),by simp [v,top]⟩
  obtain ⟨i,hi,eq⟩ := imageExhaust v (q a+q b+1) _ dist inc hp x hx
  by_cases top : i<q a
  · exact Or.inl ⟨i,top,by simpa [v,top] using eq⟩
  · exact Or.inr ⟨i-q a,by omega,by simpa [v,top] using eq⟩

noncomputable def lastDelta (a : RowN N G) := delta (sample a (q a)) (sample a (q a-1))

theorem qRange {a : RowN N G} (ha : Regular a) : 2≤q a := ha.2.2

private theorem predecessor {a b : RowN N G} (ha : Regular a) (hb : Regular b)
    (ok : Compatible a b) (hp : Pair a b) {i : Nat} (ipos : 0<i) (hi : i≤q b) :
    ∃ j, j<i ∧ sample b i=lastDelta a+sample b j := by
  have pos := qRange ha
  let L := q a-1
  have Llt : L<q a := by unfold L; omega
  have base : lastDelta a+sample a L=sample a (q a) := delta_spec _ _
  have dmem : B a (lastDelta a) := (forward ha Llt (Nat.le_refl _)).1
  have dne : lastDelta a≠0 := deltaNotZero ha Llt (Nat.le_refl _)
  have ymem := sampleMem hb hi
  have yne : sample b i≠0 := by
    rw [←sampleZero b]
    exact Ne.symm (forward hb ipos hi).2
  have s : plus (B a) (B b) (sample a L + sample b i) :=
    ⟨_,_,sampleMem ha (by omega),ymem,rfl⟩
  rcases decomposeSum ha hb ok hp _ s with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · by_cases short : j<L
    · exact False.elim ((noBack ha ok short (by omega) ymem) eq)
    · have same : j=L := by unfold L at *; omega
      rw [same] at eq
      exact False.elim (yne (RegisterLower.cancel _ _ _ (eq.trans (RegisterLower.rightZero _).symm)))
  · have link : sample b i=lastDelta a+sample b j := by
      apply RegisterLower.cancel (sample a L)
      rw [←add_assoc,add_comm (sample a L) (lastDelta a),base]
      exact eq
    refine ⟨j,?_,link⟩
    by_cases early : j<i
    · exact early
    · by_cases equal : i=j
      · rw [←equal] at link
        exact False.elim (dne (cancelR _ _ (sample b i) (link.symm.trans (zero_add _).symm)))
      · have later : i<j := by omega
        exact False.elim ((noBack hb (compatibleSwap ok) later hj dmem)
          ((add_comm _ _).trans link.symm))

private theorem rightProgression {a b : RowN N G} (ha : Regular a) (hb : Regular b)
    (ok : Compatible a b) (hp : Pair a b) (i : Nat) (hi : i≤q b) :
    sample b i=mul (lastDelta a) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases zero : i=0
    · subst i; exact sampleZero b
    obtain ⟨j,lt,link⟩ := predecessor ha hb ok hp (by omega : 0<i) hi
    have prev := ih j lt (by omega)
    rw [prev] at link
    change sample b i=mul (lastDelta a) (j+1) at link
    by_cases next : j+1=i
    · rwa [next] at link
    · have smaller : j+1<i := by omega
      have wrong := ih (j+1) smaller (by omega)
      exact False.elim ((forward hb smaller hi).2 (wrong.trans link.symm))

theorem sharedProgression {a b : RowN N G} (ha : Regular a) (hb : Regular b)
    (ok : Compatible a b) (hp : Pair a b) :
    ∃ d, (∀ i, i≤q a → sample a i=mul d i) ∧ (∀ i, i≤q b → sample b i=mul d i) := by
  have pb := rightProgression ha hb ok hp
  have pa := rightProgression hb ha (compatibleSwap ok) (pairSwap hp)
  have pos := qRange hb
  have eq : lastDelta b=lastDelta a := by
    apply (delta_eq _ _ _).mpr
    rw [pb (q b) (Nat.le_refl _),pb (q b-1) (by omega)]
    exact congrArg (mul (lastDelta a)) (show q b=q b-1+1 by omega)
  exact ⟨lastDelta a,by simpa [eq] using pa,pb⟩

#print axioms sharedProgression
end Slope

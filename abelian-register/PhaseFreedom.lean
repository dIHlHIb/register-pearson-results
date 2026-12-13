import PhaseDecoder

/-! The interior of the phase grid is exactly the set of messages
on which all valid decoders agree. Isolating a single message also
covers unused states, since those impose no restriction. -/
namespace Slope
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G}
variable {t N c r D k : Nat} {e : RegisterLower.Code G} {h : Nat → Nat}

private theorem atMessage {y : G}
    (ok : ∃ dec, Register.Works t N D e dec) (v : Nat)
    (valid : ∀ x, Fits t N x → msg t e x=y → count t x≤v+D ∧ v≤count t x+D) :
    ∃ dec, Register.Works t N D e dec ∧ dec y=v := by
  classical
  obtain ⟨old,works⟩ := ok
  refine ⟨fun s => if s=y then v else old s,?_,by simp⟩
  intro x fit
  by_cases same : msg t e x=y
  · simpa only [if_pos same] using valid x fit same
  · simpa only [if_neg same] using works x fit

private theorem strictEnds (rect : (r+1)*(c+1)=N+1)
    (budget : r*t=2*D) (small : ∀ i, i<t → h i≤r)
    (form : ∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0)
    (gen : Generates d)
    (cap : c*t+count t (fun i => if h i=0 then 0 else 1) < (Group.elems (G:=G)).length)
    (lt : k < (Group.elems (G:=G)).length)
    (x : Inputs) (fit : Fits t N x) (hit : msg t e x=mul d k+msg t e (fun _ => 0)) :
    (r+1)*k ≤ count t x+count t h ∧ count t x+count t h ≤ (r+1)*k+2*D ∧
    (count t x+count t h=(r+1)*k → count t (fun i => if h i=0 then 0 else 1)≤k) ∧
    (count t x+count t h=(r+1)*k+2*D → k≤c*t) := by
  let q := fun i => (x i+h i)/(r+1)
  let f := fun i => (r+1)*q i
  let all := fun i => x i+h i
  have lo (i : Nat) (_ : i<t) : f i≤all i := Nat.mul_div_le _ _
  have hi (i : Nat) (_ : i<t) : all i≤f i+r := by
    have rem := Nat.mod_add_div (x i+h i) (r+1)
    have bound := Nat.mod_lt (x i+h i) (by omega : 0<r+1)
    unfold all f q
    omega
  have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
  have qlt : count t q < (Group.elems (G:=G)).length := by
    have boundQ := Counting.mono t q (fun i => c+(if h i=0 then 0 else 1)) (by
      intro i it
      have low := lo i it
      have := fit i it
      have := small i it
      unfold f all at low
      change q i ≤ c+(if h i=0 then 0 else 1)
      split
      · apply Nat.le_of_not_gt
        intro bad
        have prod := Nat.mul_le_mul_left (r+1) bad
        rw [Nat.add_zero,Nat.mul_succ] at prod
        omega
      · apply Nat.le_of_not_gt
        intro bad
        have prod := Nat.mul_le_mul_left (r+1) bad
        rw [Nat.mul_succ,Nat.mul_succ] at prod
        omega)
    rw [Counting.add,Counting.const,Nat.mul_comm t c] at boundQ
    exact Nat.lt_of_le_of_lt boundQ cap
  have sumQ : count t q=k := by
    have eq := cancelR _ _ _ ((phaseSum t e d x q (fun i it => form i it _ (fit i it))).symm.trans hit)
    exact Nat.le_antisymm
      (Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big qlt eq.symm))
      (Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big lt eq))
  have low := Counting.mono _ _ _ lo
  have high := Counting.mono _ _ _ hi
  have sumF : count t f=(r+1)*k := by unfold f; rw [Counting.scale,sumQ]
  have sumX : count t all=count t x+count t h := Counting.add _ _ _
  have sumHigh : count t (fun i => f i+r)=(r+1)*k+2*D := by
    rw [Counting.add,sumF,Counting.const,Nat.mul_comm t r,budget]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro exactLow
    have onGrid := equalCount t _ _ lo (by omega)
    rw [←sumQ]
    apply Counting.mono
    intro i it
    have atRow := onGrid i it
    unfold f all at atRow
    split
    · exact Nat.zero_le _
    · apply Nat.le_of_not_gt
      intro bad
      rw [show q i=0 by omega,Nat.mul_zero] at atRow
      omega
  · intro exactHigh
    have onGrid := equalCount t _ _ hi (by omega)
    have boundQ := Counting.mono t q (fun _ => c) (by
      intro i it
      change q i ≤ c
      apply Nat.le_of_not_gt
      intro bad
      have prod := Nat.mul_le_mul_left (r+1) bad
      rw [Nat.mul_succ] at prod
      have atRow := onGrid i it
      change x i+h i=(r+1)*q i+r at atRow
      have := fit i it
      have := small i it
      omega)
    rwa [sumQ,Counting.const,Nat.mul_comm t c] at boundQ

theorem phaseDecoderIff (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (budget : r*t=2*D) (small : ∀ i, i<t → h i≤r)
    (form : ∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0)
    (gen : Generates d)
    (cap : c*t+count t (fun i => if h i=0 then 0 else 1) < (Group.elems (G:=G)).length)
    (k : Nat) (lt : k < (Group.elems (G:=G)).length) :
    (∀ a b, Register.Works t N D e a → Register.Works t N D e b →
      a (mul d k+msg t e (fun _ => 0))=b (mul d k+msg t e (fun _ => 0))) ↔
    count t (fun i => if h i=0 then 0 else 1) ≤ k ∧ k ≤ c*t := by
  constructor
  · intro same
    have ok := phaseSufficient rect (Nat.le_of_eq budget) small form gen cap
    let y := mul d k+msg t e (fun _ => 0)
    let v := (r+1)*k+D-count t h
    have ends := strictEnds rect budget small form gen cap lt
    have sumH := Counting.mono t h (fun _ => r) small
    rw [Counting.const,Nat.mul_comm t r,budget] at sumH
    obtain ⟨a,wa,va⟩ := atMessage (y:=y) ok v (by
      intro x fit hit
      obtain ⟨l,u,_⟩ := ends x fit hit
      unfold v
      omega)
    constructor
    · apply Nat.le_of_not_gt
      intro early
      obtain ⟨b,wb,vb⟩ := atMessage (y:=y) ok (v+1) (by
        intro x fit hit
        obtain ⟨l,u,first,_⟩ := ends x fit hit
        unfold v
        omega)
      have eq : a y=b y := same _ _ wa wb
      omega
    · apply Nat.le_of_not_gt
      intro late
      have top := Nat.mul_le_mul_right t hc
      have big := Nat.mul_le_mul_left (r+1) (show t<k by omega)
      rw [Nat.mul_succ,Nat.succ_mul r t] at big
      obtain ⟨b,wb,vb⟩ := atMessage (y:=y) ok (v-1) (by
        intro x fit hit
        obtain ⟨l,u,_,last⟩ := ends x fit hit
        unfold v
        omega)
      have eq : a y=b y := same _ _ wa wb
      unfold v at *
      omega
  · rintro ⟨lo,hi⟩ a b wa wb
    have pa := phaseForcedDecoder wa rect budget small form k lo hi
    have pb := phaseForcedDecoder wb rect budget small form k lo hi
    omega

#print axioms phaseDecoderIff
end Slope

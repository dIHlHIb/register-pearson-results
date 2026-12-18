import Rated
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

/-- A residual spread below r-1 misses at least one residue in each
    color. Both missing residues have sufficiently many representatives. -/
theorem forcedSpread {r : Nat} (h : Few f n)
    (size : (r=51 ∧ n≤9) ∨ (r=52 ∧ n≤7)) :
    ∃ i j, i≤255 ∧ j≤255 ∧ f.bit i=f.bit j ∧
      (r:Int)-1≤(i:Int)-r*f.m i-((j:Int)-r*f.m j) := by
  apply Classical.byContradiction;intro no
  let R (i : Nat) := (i:Int)-r*f.m i
  have pos : 0<r := by omega
  have key (i j : Nat) (x : i≤255) (y : j≤255) (e : f.bit i=f.bit j) (a : f.m i=f.m j) :
      i+2≤j+r := by
    have H : (i:Int)-r*f.m i-((j:Int)-r*f.m j)<(r:Int)-1 :=
      Int.lt_of_not_ge (fun k => no ⟨i,j,x,y,e,k⟩)
    rw [a] at H;omega
  have miss (b : Bool) : ∃ t : Nat, t<r ∧ ∀ i, i≤255 → f.bit i=b → i%r≠t := by
    by_cases hb : ∃ i, i≤255 ∧ f.bit i=b
    · obtain ⟨i,hb,hj⟩ := hb
      obtain ⟨j,u,v,m⟩ := extreme (fun i => f.bit i=b) R hb hj
      refine ⟨((R j-1)%r).toNat,?_,?_⟩
      · rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
      intro a l e y
      have L := m a l e
      have H : R a-R j<(r:Int)-1 := Int.lt_of_not_ge (fun k => no ⟨a,j,l,u,e.trans v.symm,k⟩)
      unfold R at *
      rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    exact ⟨0,pos,fun i x y => (hb ⟨i,x,y⟩).elim⟩
  obtain ⟨l,hl,heq⟩ := h
  obtain ⟨r0,hr0,m0⟩ := miss false
  obtain ⟨r1,hr1,m1⟩ := miss true
  let K := if r=51 then 5 else 4
  have hn : n<2*K := by unfold K;split <;> omega
  have bf : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have bit0 : ∀ i, i≤255 → i%r=r0 → f.bit i=true :=
    fun i hi hr => bf _ _ (fun e => m0 i hi e hr)
  have bit1 : ∀ i, i≤255 → i%r=r1 → f.bit i=false :=
    fun i hi hr => bf _ _ (fun e => m1 i hi e hr)
  obtain ⟨pos,hpos0,hpos1⟩ : ∃ pos : Nat → Nat,
      (∀ k, k<K → pos k=r0+r*k) ∧ (∀ k, K≤k → pos k=r1+r*(k-K)) :=
    ⟨fun k => if k<K then r0+r*k else r1+r*(k-K),
      fun k hk => if_pos hk, fun k hk => if_neg (by omega)⟩
  have hle : ∀ k, k<2*K → pos k≤255 := by
    intro k hk
    by_cases q : k<K
    · have := hpos0 k q; rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [K] at * <;> omega
    · have := hpos1 k (by omega); rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [K] at * <;> omega
  have hbt : ∀ k, k<2*K → (k<K → f.bit (pos k)=true) ∧ (K≤k → f.bit (pos k)=false) := by
    intro k hk
    exact ⟨fun q => bit0 _ (hle k hk) (by have := hpos0 k q;rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega),
      fun q => bit1 _ (hle k hk) (by have := hpos1 k q;rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega)⟩
  have clash : ∀ k k', k<K → K≤k' → k<2*K → k'<2*K →
      f.bit (pos k)=f.bit (pos k') → False := by
    intro k k' q q' hk hk' hb
    have e1 := (hbt k hk).1 q
    have e2 := (hbt k' hk').2 q'
    rw [hb] at e1
    exact absurd (e1.symm.trans e2) (by decide)
  have inj : ∀ k k', k<2*K → k'<2*K → l (pos k)=l (pos k') → k=k' := by
    intro k k' hk hk' e
    obtain ⟨hm,hb⟩ := heq _ _ (hle k hk) (hle k' hk') e
    have s := key _ _ (hle k hk) (hle k' hk') hb hm
    have t := key _ _ (hle k' hk') (hle k hk) hb.symm hm.symm
    by_cases q : k<K <;> by_cases q' : k'<K
    · have := hpos0 k q; have := hpos0 k' q';rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    · exact (clash k k' q (by omega) hk hk' hb).elim
    · exact (clash k' k q' (by omega) hk' hk hb.symm).elim
    · have := hpos1 k (by omega); have := hpos1 k' (by omega);rcases size with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have := lineCount (m:=2*K) (n:=n) (fun k => l (pos k))
    (fun k hk => hl _ (hle k hk)) inj
  omega

#print axioms forcedSpread
end RegisterLimit.Readout.Cut

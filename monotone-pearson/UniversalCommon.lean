import UniversalPad
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

open Ledger

theorem repeated (B n i : Nat) (f : Seq) :
    let c : Lane := ⟨1,1,f⟩
    let cs := List.replicate B c
    width n cs=B*((1+n)+(1+n)) ∧ watts cs=2*B ∧
    answer cs i=(B:Int)*(2*f i-1) := by
  induction B with
  | zero => simp [width,watts,answer]
  | succ B ih =>
    obtain ⟨a,b,d⟩ := ih
    dsimp only
    rw [List.replicate_succ,width,a,Nat.succ_mul,Nat.add_comm (Lane.len _ _)]
    refine ⟨rfl,?_,?_⟩
    · unfold watts at *
      rw [List.map_cons,List.sum_cons,b]
      simp only [Lane.power,Int.natCast_one,Int.natCast_succ];omega
    · unfold answer at *
      rw [List.map_cons,List.sum_cons,d,Int.natCast_succ,Int.add_mul,Int.one_mul]
      simp only [Lane.value,total,Int.one_mul,Nat.add_zero];omega

/-- One binary text, all N-bit words and their exact two scores.
The same period, variance and integer energy work for every word. -/
theorem common (N B : Nat) (np : 0<N) :
    let p := N*2^N
    let W := (B+1)*(p+p)
    ∃ x : Seq, binary x ∧ (∀ i, 4*cov W (shift x i) (shift x i)=(W:Int)*W) ∧
      ∀ b, signs b → ∃ y, AP y W (4*B+2) ∧ total W y=0 ∧ energy y W=2*B ∧
        ∀ i, i<N → product x y W i=(B:Int)*b i ∧
          cov W (shift x i) y=(W:Int)*(B*b i) := by
  intro p W
  let n := p-1
  let c : Lane := ⟨1,1,book N⟩
  let cs := List.replicate B c
  let w := width n cs
  have hp : 0<p := Nat.mul_pos np (Nat.pow_pos (by decide))
  have eq : 1+n=p := by unfold n;omega
  have size : W=w+(p+p) := by
    have t : w=B*((1+n)+(1+n)) := (repeated B n 0 (book N)).1
    rw [t,eq];exact Nat.succ_mul B _
  have bits : ∀ a ∈ cs, binary a.b := by
    intro a ha
    have h := (List.mem_replicate.mp ha).2
    subst a
    exact fun _ => bitBool _ _
  let x := assemble n Lane.text cs
  let y := assemble n Lane.wave cs
  obtain ⟨ap,zeroY,pow,half⟩ := layout n cs
  let X := loop W (cat w x (cat p zero (fun _ => 1)))
  have t := extend x y w p (4*cs.length) (outputBinary n cs bits) half ap zeroY
  rw [←size] at t
  obtain ⟨bin,pre,padOk,var⟩ := t
  refine ⟨X,bin,var,?_⟩
  intro b sb
  obtain ⟨q,hq,hb⟩ := dictionary N np b sb
  change q+N≤p at hq
  obtain ⟨a,z,u,v⟩ := padOk q (by omega)
  rw [show cs.length=B from List.length_replicate] at a
  refine ⟨place w q y,a,z,?_,?_⟩
  · rw [u]
    exact pow.trans (repeated B n 0 (book N)).2.1
  intro i hi
  have d : product X (place w q y) W i=(B:Int)*b i := by
    rw [v,assembledValue n (q+i) (by omega) cs X pre,
      (repeated B n (q+i) (book N)).2.2,hb i hi]
  refine ⟨d,?_⟩
  rw [cov,z,Int.mul_zero,Int.sub_zero,←d]
  congr 1
  apply congrSum; intro j _
  rw [shift,Int.mul_comm]

#print axioms repeated
#print axioms common
end TripleSearch.Universal

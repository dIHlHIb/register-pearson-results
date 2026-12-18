import ScaleCover
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {x y : Seq} {n m k l L T : Nat} {A : Int}

def Budget (x : Seq) (H : Nat) (A : Int) :=
  ∀ i y n k, n≤H → AP y n k →
    Universal.inner (shift x i) y n*Universal.inner (shift x i) y n ≤
      A*((k:Int)+1)*Universal.energy y n

theorem Budget.tail (p : Budget x n A) (d : Nat) : Budget (shift x d) n A := by
  intro i u m c a b;rw [move];exact p _ _ _ _ a b

def fee (T k : Nat) := (T+1)*k+if k=0 then 0 else T

theorem feeBound (_pos : 0<T) {j u v : Nat} (e : k=j+u+v) (_b : j≤T)
    (g : j=T ∨ u=1 ∨ v=0) (p : 0<k) : T*(j+1)+fee T v≤fee T k := by
  unfold fee
  rw [if_neg (by omega : k≠0),e,Nat.mul_add,Nat.mul_add,Nat.mul_add,
    Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.mul_one]
  by_cases l : v=0
  · rw [if_pos l];omega
  rw [if_neg l]
  by_cases q : u=0
  · subst u;rw [Nat.mul_zero];omega
  have := Nat.mul_le_mul_left T (show 1≤u by omega)
  rw [Nat.mul_one] at this;omega

def ChunkPrices (x : Seq) (T L : Nat) (A : Int) :=
  ∀ i y n j, n≤T*L → j≤T → AP y n j →
    Universal.inner (shift x i) y n*Universal.inner (shift x i) y n ≤
      A*((j:Int)+1)*Universal.energy y n

theorem ChunkPrices.tail (p : ChunkPrices x T L A) (d : Nat) :
    ChunkPrices (shift x d) T L A := by
  intro i u m c a t b;rw [move];exact p _ _ _ _ a t b

theorem shortChunks (p : ChunkPrices x T L A) (a : 0≤A) (pos : 0<T) (h : Cover L y n k) :
    (T:Int)*(Universal.inner x y n*Universal.inner x y n) ≤
      A*(fee T k:Int)*Universal.energy y n := by
  induction k using Nat.strongRecOn generalizing x y n with
  | ind k ih =>
    by_cases u : k=0
    · subst k;cases h;simp [Universal.inner,Universal.energy,total]
    obtain ⟨i,d,j,b,r,v,e,w,l,c,s,z,f,g⟩ := h.front T
    have dec : v<k := by omega
    have t := ih v dec (p.tail (i+d)) f
    have y0 : Universal.inner (shift x i) (shift y i) d=0 := by
      apply zeros;intro j q;rw [z j q,Int.mul_zero]
    have first := p 0 y i j c l s
    rw [start] at first
    have s0 : 0≤A*((T*(j+1):Nat):Int) := Int.mul_nonneg a (by omega)
    have s1 : 0≤A*(fee T v:Int) := Int.mul_nonneg a (by omega)
    have next : (T:Int)*(Universal.inner x y (i+d)*Universal.inner x y (i+d))≤
        A*((T*(j+1):Nat):Int)*Universal.energy y (i+d) := by
      rw [Universal.expand,y0,Int.add_zero,full]
      apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left
        (Int.le_add_of_nonneg_right (energyPos _ _)) s0)
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one]
      apply regroup (Int.mul_le_mul_of_nonneg_left first (show (0:Int)≤T by omega))
      · rfl
      ac_rfl
    have both := Lag.glue _ _ _ _ _ _ _ (by omega) s0 s1
      (energyPos _ _) (energyPos _ _) next t
    rw [e,Universal.expand,full]
    apply Int.le_trans both
    apply Int.mul_le_mul_of_nonneg_right _ (Int.add_nonneg (energyPos _ _) (energyPos _ _))
    rw [←Int.mul_add,←Int.natCast_add]
    have := feeBound pos w l g (by omega)
    exact Int.mul_le_mul_of_nonneg_left (by omega) a


theorem chunks (p : Budget x (T*L) A) (a : 0≤A) (pos : 0<T) (h : Cover L y n k) :
    (T:Int)*(Universal.inner x y n*Universal.inner x y n) ≤
      A*(fee T k:Int)*Universal.energy y n :=
  shortChunks (fun i u m j t _ => p i u m j t) a pos h

#print axioms shortChunks
#print axioms chunks
end TripleSearch.Frame

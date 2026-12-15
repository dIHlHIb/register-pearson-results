import SharpProjection
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem monotone (a s : Int) (pos : 0≤s) {i j : Nat} (le : i≤j) :
    ap a s i≤ap a s j :=
  Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) pos) _

theorem takeLeft (y x : Seq) (bin : binary x) (ord : ∀ i j, i≤j → y i≤y j)
    (h t : Nat) : ∃ u, u≤h ∧ total u y≤product x y h t := by
  induction h with
  | zero => exact ⟨0,by omega,Int.le_refl _⟩
  | succ h ih =>
    obtain ⟨u,le,v⟩ := ih
    rcases bin (t+h) with b|b
    · refine ⟨u,by omega,?_⟩
      unfold product at *
      rw [total,b,Int.mul_zero,Int.add_zero];exact v
    · refine ⟨u+1,by omega,?_⟩
      unfold product at *
      rw [total,total,b,Int.mul_one]
      exact Int.add_le_add v (ord _ _ le)

theorem suffix (y x : Seq) (bin : binary x) (ord : ∀ i j, i≤j → y i≤y j)
    (h t : Nat) : ∃ u, u≤h ∧ product x y h t≤tail y h u := by
  induction h with
  | zero => exact ⟨0,by omega,Int.le_refl _⟩
  | succ h ih =>
    obtain ⟨u,le,v⟩ := ih
    by_cases neg : y h≤0
    · refine ⟨0,by omega,?_⟩
      have f : product x y (h+1) t≤total (h+1) (fun _ => 0) := by
        apply PatternBound.mono
        intro i hi
        have z := ord i h (by omega)
        rcases bin (t+i) with b|b <;> simp only [b,Int.mul_one,Int.mul_zero] <;> omega
      rw [Carrier.flat,Int.mul_zero] at f
      exact f
    refine ⟨u+1,by omega,?_⟩
    unfold tail at v ⊢
    unfold product at v ⊢
    rw [total,total,Nat.add_sub_add_right,shift,show h-u+u=h by omega]
    rcases bin (t+h) with b|b <;> rw [b] <;> simp only [Int.mul_one,Int.mul_zero] <;> omega

theorem compare (x y : Seq) (bin : binary x) (ord : ∀ i j, i≤j → y i≤y j)
    (h m t : Nat) :
    ∃ u v, u≤h ∧ v≤h ∧ product x y (h+m) (t+h)-product x y (h+m) t ≤
      tail y (h+m) v-total u y := by
  obtain ⟨u,le,p⟩ := takeLeft y x bin ord h t
  obtain ⟨v,lt,q⟩ := suffix (shift y m) (shift x m) (fun _ => bin _)
    (fun i j ij => ord (m+i) (m+j) (by omega)) h (t+h)
  have eq : tail (shift y m) h v=tail y (h+m) v := by
    unfold tail
    apply congrArg
    funext i
    simp only [shift]
    rw [show m+(h-v+i)=h+m-v+i by omega]
  rw [eq] at q
  have middle : product x y m (t+h)≤product (shift x h) (shift y h) m t := by
    apply PatternBound.mono; intro i _
    simp only [shift,show h+(t+i)=t+h+i by omega]
    apply Int.mul_le_mul_of_nonneg_right (ord i (h+i) (by omega))
    rcases bin (t+h+i) with g|g <;> omega
  refine ⟨u,v,le,lt,?_⟩
  rw [splitProduct _ _ h m t,Nat.add_comm h m,splitProduct _ _ m h (t+h),Nat.add_comm m h]
  omega

#print axioms monotone
#print axioms takeLeft
#print axioms suffix
#print axioms compare
end TripleSearch.Lag

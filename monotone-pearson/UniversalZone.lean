import UniversalPrice
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def Zone (w : Seq) (N D : Nat) (E : Int) :=
  (∀ i, N≤i → w i=0) ∧
  (∀ d, d≤D → Trains.corr w N d = if d=0 then E else 0)

def spaced (a b : Seq) (m D : Nat) := Ledger.cat (m+D) a b

theorem splitCorr (a b : Seq) (m D d : Nat) (ha : Trains.signs a m)
    (small : d≤D) :
    Trains.corr (spaced a b m D) (m+D+m) d =
    Trains.corr a m d+Trains.corr b m d := by
  unfold Trains.corr
  rw [splitSum,splitSum]
  have u : total m (fun i => spaced a b m D i*spaced a b m D (i+d)) =
      total m (fun i => a i*a (i+d)) := by
    apply congrSum;intro i hi;unfold spaced Ledger.cat
    rw [if_pos (by omega),if_pos (by omega)]
  have v : total D (fun i => spaced a b m D (m+i)*spaced a b m D (m+i+d)) = 0 := by
    have q : total D (fun i => spaced a b m D (m+i)*spaced a b m D (m+i+d)) =
        total D (fun _ => 0) := by
      apply congrSum;intro i hi;unfold spaced Ledger.cat
      rw [if_pos (by omega),ha.2 _ (by omega),Int.zero_mul]
    rw [q,Carrier.flat,Int.mul_zero]
  rw [u,v,Int.add_zero]
  congr 1
  apply congrSum;intro i _
  unfold spaced Ledger.cat
  rw [if_neg (by omega),if_neg (by omega),
    show m+D+i-(m+D)=i by omega,show m+D+i+d-(m+D)=i+d by omega]

theorem zone (j D : Nat) :
    let m := 2^j
    ∃ w, Zone w (m+D+m) D (2*m) ∧ (∀ i, w i=0 ∨ w i=1 ∨ w i= -1) := by
  intro m
  obtain ⟨a,b,ha,hb,c⟩ := Trains.golay j
  refine ⟨spaced a b m D,⟨?_,?_⟩,?_⟩
  · intro i hi
    unfold spaced Ledger.cat
    rw [if_neg (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) hi)),hb.2 _ (by change m≤_;have p : (0:Int)≤m := Int.ofNat_nonneg m; omega)]
  · intro d hd
    rw [splitCorr a b m D d ha hd]
    split
    · next z => rw [z,Trains.self _ _ ha,Trains.self _ _ hb];omega
    · exact c d (by omega)
  · intro i
    unfold spaced Ledger.cat
    split
    · by_cases e : i<2^j
      · exact Or.inr (ha.1 _ e)
      · exact Or.inl (ha.2 _ (by omega))
    · by_cases e : i-(m+D)<2^j
      · exact Or.inr (hb.1 _ e)
      · exact Or.inl (hb.2 _ (by omega))

#print axioms splitCorr
#print axioms zone
end TripleSearch.Universal

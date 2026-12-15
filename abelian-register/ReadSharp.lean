import ReadBound
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

def reverse (f : Row) (k : Int) : Row := ⟨fun i => k-f.m i,f.bit⟩
theorem revRun (p : Run (t.map (fun f => reverse f 0)) x z b) : Run t x (-z) b := by
  induction t generalizing x z b with
  | nil => cases p;rw [Int.neg_zero];exact .nil
  | cons f t ih =>
    rw [List.map_cons] at p
    cases p with
    | @cons _ _ x z b i hi h =>
      rw [show -((reverse f 0).m i+z)=f.m i+ -z by dsimp [reverse];omega]
      exact Run.cons i hi (ih h)

theorem signedLower (ok : Works s U V D) (len : s.length=256) : 6527≤D := by
  by_cases a : 0≤U
  · exact affineLower ok len a
  cases s with
  | nil => simp at len
  | cons f t =>
    let l := reverse f 1023::t.map (fun r => reverse r 0)
    have same : l.length=256 := by simpa [l] using len
    have p : Works l (-U) (fun b => V b+U*1023) D := by
      intro x z b p
      unfold l at p
      cases p with
      | @cons _ _ x z b i hi q =>
        have v := ok _ _ _ (Run.cons i hi (revRun q))
        have e : ((reverse f 1023).m i+z)%1024 = 1023-(f.m i+ -z)%1024 := by
          dsimp only [reverse];omega
        rw [e,Int.neg_mul,Int.mul_sub]
        dsimp only [reverse] at *;omega
    exact affineLower p same (by omega)

def short : Row := ⟨fun x => min (x/51) 4,fun _ => false⟩
def full : Row := ⟨fun x => x/51,fun _ => false⟩
def first : Row := ⟨fun x => (x/51)%3,fun x => decide (153≤x)⟩

theorem shortBlock {n : Nat} (p : Run (List.replicate n short) x z b) :
    b=false ∧ 0≤z ∧ z≤4*(n:Int) ∧ 0≤x-51*z ∧ x-51*z≤51*(n:Int) := by
  induction n generalizing x z b with
  | zero => cases p;simp
  | succ n ih =>
    rw [List.replicate_succ] at p
    cases p with
    | cons i hi h =>
      obtain ⟨rfl,lo,hd,l,u⟩ := ih h
      simp only [short,Bool.false_xor,Int.natCast_add,Int.natCast_one]
      exact ⟨trivial,by omega,by omega,by omega,by omega⟩

def scheme := first::full::List.replicate 254 short
def bias (b : Bool) : Int := if b then 6527+153 else 6527

theorem sharp : Works scheme 51 bias 6527 := by
  intro x z b p
  cases p with
  | cons i hi h =>
    cases h with
    | cons j hj q =>
      obtain ⟨rfl,u,v,d,e⟩ := shortBlock q
      simp only [bias,first,full,Bool.false_xor,Bool.xor_false,decide_eq_true_eq]
      split <;> omega

theorem affineExact (D : Nat) :
    (∃ (s : List Row) (U : Int) (V : Bool → Int), s.length=256 ∧ Works s U V D) ↔
    6527≤D := by
  constructor
  · rintro ⟨s,U,V,n,p⟩;exact signedLower p n
  intro cost
  refine ⟨scheme,51,bias,by simp only [scheme,List.length_cons,List.length_replicate],?_⟩
  intro x z b p
  have := sharp _ _ _ p;omega
#print axioms signedLower
#print axioms sharp
#print axioms affineExact

end RegisterLimit.Readout

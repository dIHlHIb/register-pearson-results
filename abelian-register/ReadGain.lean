import ReadRows
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

def Double (t : List Row) (U : Int) (T : Int → Int) :=
  (∀ x y z w b c, Run t x z b → Run t y w c → 2*(x-y) - U*(T z-T w) ≤ 26104) ∧
  (∀ z w, (T z-T w)%1024=(2*(z-w))%1024)

theorem averaged (ok : Works (f::t) U V D) (small : D≤6526)
    {j : Nat} (lim : j≤255) (e : Neutral t V (f.bit 0) (f.bit j)) :
    Double t U (fun z => (f.m 0+z)%1024+(f.m j+z)%1024) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro z w
    dsimp only
    rw [Int.sub_emod,←Int.add_emod,←Int.add_emod,←Int.sub_emod]
    congr 1;omega
  intro x y z w b c a d
  have h := ok _ _ _ (Run.cons 0 (by decide) a)
  have h' := ok _ _ _ (Run.cons j lim a)
  have k := ok _ _ _ (Run.cons 0 (by decide) d)
  have k' := ok _ _ _ (Run.cons j lim d)
  have := e _ _ _ _ _ _ a d
  dsimp only
  rw [Int.mul_sub U,Int.mul_add U,Int.mul_add U]
  omega

theorem wrapUnique {a b t : Int} (la : -511≤a ∧ a≤511) (lb : -511≤b ∧ b≤511)
    (ca : a%1024=t%1024) (cb : b%1024=t%1024) : a=b := by omega

theorem shortMove {T : Int → Int} (ok : Double (f::t) U T) (large : 53≤U)
    (a : Run t x z b) {i j : Nat} (u : i≤255) (v : j≤255) :
    -511≤T (f.m i+z)-T (f.m j+z) ∧ T (f.m i+z)-T (f.m j+z)≤511 := by
  have p := ok.1 _ _ _ _ _ _ (Run.cons i u a) (Run.cons j v a)
  have q := ok.1 _ _ _ _ _ _ (Run.cons j v a) (Run.cons i u a)
  have bound (s t : Int) (e : U*(s-t)≤26614) : s-t≤511 := by
    by_cases h : s-t≤511
    · exact h
    have c := Int.mul_le_mul_of_nonneg_left (show 512≤s-t by omega) (show 0≤U by omega)
    omega
  rw [Int.mul_sub U] at p q
  exact ⟨by have := bound (T (f.m j+z)) (T (f.m i+z)) (by rw [Int.mul_sub U];omega);omega,
    bound _ _ (by rw [Int.mul_sub U];omega)⟩

theorem pairGain (A : Nat → Int) (pos : 53≤U)
    (even : ∀ i j, (A i-A j)%2=0) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ 104≤2*((i:Int)-j)-U*(A i-A j) := by
  by_cases p : ∃ i, i<52 ∧ A i<A (i+1)
  · obtain ⟨i,le,e⟩ := p
    have := even i (i+1)
    have := Int.mul_le_mul_of_nonneg_left (show A i-A (i+1)≤ -2 by omega) (show 0≤U by omega)
    exact ⟨i,i+1,by omega,by omega,by omega⟩
  have h (i : Nat) (le : i≤52) : A i≤A 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have : A (i+1)≤A i := Int.le_of_not_gt (fun v => p ⟨i,by omega,v⟩)
      omega
  have u := h 52 (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show A 52-A 0≤0 by omega) (show 0≤U by omega)
  exact ⟨52,0,by decide,by decide,by omega⟩

theorem gainTotal {T : Int → Int} (ok : Double t U T) (large : 53≤U) :
    ∃ x y z w b c, Run t x z b ∧ Run t y w c ∧
      104*(t.length:Int)≤2*(x-y)-U*(T z-T w) := by
  induction t generalizing T with
  | nil => exact ⟨_,_,_,_,_,_,.nil,.nil,by simp⟩
  | cons f t ih =>
    have tail : Double t U (fun z => T (f.m 0+z)) := by
      constructor
      · intro x y z w b c p q
        simpa using ok.1 _ _ _ _ _ _ (Run.cons 0 (by omega) p) (Run.cons 0 (by omega) q)
      intro z w
      rw [ok.2];omega
    obtain ⟨x,y,z,w,b,c,p,q,s⟩ := ih tail
    obtain ⟨i,j,a,d,h⟩ := pairGain (fun i => T (f.m i+z)) large (by
      intro i j
      dsimp only
      rw [←Int.emod_emod_of_dvd _ (by decide : (2:Int)∣1024),ok.2,
        Int.emod_emod_of_dvd _ (by decide : (2:Int)∣1024)]
      omega)
    have eq := wrapUnique (shortMove ok large p d (j:=0) (by decide))
      (shortMove ok large q d (j:=0) (by decide)) (t:=2*(f.m j-f.m 0))
      (by rw [ok.2];omega) (by rw [ok.2];omega)
    refine ⟨_,_,_,_,_,_,.cons i a p,.cons j d q,?_⟩
    have m := congrArg (fun n => U*n) eq
    dsimp only at m
    rw [Int.mul_sub U,Int.mul_sub U] at m
    rw [Int.mul_sub U] at s h
    rw [Int.mul_sub U,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem maxGain (ok : Works s U V D) (n : s.length=256) (small : D≤6526) : U≤52 := by
  by_cases l : U≤52
  · exact l
  obtain ⟨f,t,j,len,v,p,e,_⟩ := anchor n V
  have a := averaged (fun _ _ _ h => ok _ _ _ (p _ _ _ h)) small v e
  obtain ⟨x,y,z,w,b,c,r,q,g⟩ := gainTotal a (by omega)
  have := a.1 _ _ _ _ _ _ r q
  dsimp only at this
  rw [len] at g;omega
#print axioms maxGain

end RegisterLimit.Readout

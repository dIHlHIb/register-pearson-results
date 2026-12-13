import MarginSharp
namespace Pulses
open BlockError CorrelationKernel
variable {W L m i u : Nat}

def train (W L : Nat) (f : Seq) (x : Nat) : Int :=
  if W-1≤x ∧ (x-(W-1))%L=0 then f ((x-(W-1))/L) else 0

def wave (W L x : Nat) : Int :=
  if W-L≤x then (if (W-1-x)%2=0 then 1 else -1) else 0

def prod (W L : Nat) (f : Seq) (i j : Nat) :=
  train W L f (i+j)*wave W L j

theorem totalAt {f : Seq} (n u : Nat) (hu : u<n)
    (zero : ∀ j, j<n → j≠u → f j=0) : total n f=f u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases last : u=n
    · subst u
      have empty (k) (le : k≤n) : total k f=0 := by
        induction k with
        | zero => rfl
        | succ k q => rw [total,q (by omega),zero k (by omega) (by omega),Int.add_zero]
      rw [empty n (by omega),Int.zero_add]
    rw [ih (by omega) (by intro j hj ne; exact zero _ (by omega) ne),
      zero n (by omega) (by omega),Int.add_zero]

theorem inner (f : Seq) (length : L=2*m) (pos : 0<L) (fit : L≤W) (i : Nat) :
    total W (prod W L f i) = f (i/L)*(if i%2=0 then 1 else -1) := by
  let k := i%L
  have rem := Nat.mod_lt i pos
  have e := Nat.div_add_mod i L
  have mult : L*(i/L)%2=0 := by rw [length,Nat.mul_assoc,Nat.mul_mod_right]
  have parity : k%2=i%2 := by
    have p := congrArg (fun x => x%2) e
    dsimp only at p
    rw [Nat.add_mod,mult,Nat.zero_add,Nat.mod_mod] at p
    exact p
  let z := W-1-k
  have bound : z<W := by unfold z; omega
  have eq : i+z-(W-1)=L*(i/L) := by unfold z k; omega
  have zh : W-1≤i+z := by unfold z k; omega
  have late : W-L≤z := by unfold z k; omega
  rw [totalAt W z bound]
  · unfold prod train wave
    rw [if_pos ⟨zh,by rw [eq,Nat.mul_mod_right]⟩,if_pos late,
      show W-1-z=k by unfold z k; omega,parity,eq,Nat.mul_div_cancel_left _ pos]
  intro j hj ne
  unfold prod train wave
  by_cases low : W-L≤j
  · rw [if_neg]
    · exact Int.zero_mul _
    rintro ⟨ge,mod⟩
    have b := Nat.div_add_mod (i+j-(W-1)) L
    rw [mod,Nat.add_zero] at b
    have same : (i+j-(W-1))/L=i/L := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt; intro bad
        have := Nat.mul_le_mul_left L bad
        rw [Nat.mul_succ] at this
        omega
      · apply Nat.le_of_not_gt; intro bad
        have := Nat.mul_le_mul_left L bad
        rw [Nat.mul_succ] at this
        omega
    rw [same] at b
    unfold z k at ne
    omega
  rw [if_neg low,Int.mul_zero]

theorem pattern (length : L=2*m) (fit : L≤W) :
    total W (wave W L)=0 ∧ total W (fun j => wave W L j*wave W L j)=L := by
  have init (p) (hp : p≤W-L) :
      total p (wave W L)=0 ∧ total p (fun j => wave W L j*wave W L j)=0 := by
    induction p with
    | zero => exact ⟨rfl,rfl⟩
    | succ p ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have z : wave W L p=0 := by rw [wave,if_neg (by omega)]
      simp [total,a,b,z]
  have pairs (j) (hj : j≤m) :
      total (W-L+2*j) (wave W L)=0 ∧
      total (W-L+2*j) (fun k => wave W L k*wave W L k)=2*(j:Int) := by
    induction j with
    | zero => simpa using init (W-L) (by omega)
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have f : wave W L (W-L+2*j) = -1 := by
        rw [wave,if_pos (by omega),if_neg (by omega)]
      have g : wave W L (W-L+2*j+1)=1 := by
        rw [wave,if_pos (by omega),if_pos (by omega)]
      rw [show W-L+2*(j+1)=W-L+2*j+1+1 by omega]
      simp only [total,a,b,f,g,Int.natCast_add,Int.natCast_one]
      omega
  have e := pairs m (by omega)
  rw [show W-L+2*m=W by omega] at e
  exact ⟨e.1,by omega⟩
#print axioms inner
#print axioms pattern
end Pulses

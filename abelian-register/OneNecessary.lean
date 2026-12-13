import TwoBit

/-! Three inputs in 0..3 and absolute error one. Eight states suffice
even with identical local tables, while every single-step floor grid
in TwoBit.Grid has ten states. -/
namespace OneNecessary
open Register Counting

def mixed (i x : Nat) := if i=0 then x else 2*(x/2)

theorem mixedWorks : DetUpper.Works 3 3 1 8 mixed (fun y => y+1) := by
  intro x fit
  have a := fit 0 (by decide)
  have b := fit 1 (by decide)
  have c := fit 2 (by decide)
  simp [Counting.count,mixed]
  omega

theorem cyclic : Register.Cyclic 3 3 1 8 := ⟨by decide,_,_,mixedWorks⟩
theorem feasible : Register.Feasible 3 3 1 8 := Register.implements cyclic

/-- Bits 0 and 1 store the quotient sum (at most 3). Bit 2 stores
the parity of the three input remainders. -/
def uniform (x : Nat) : Nat := x/2+4*(x%2)
def decode (y : Nat) : Nat := 2*(y%4)+(y/4)+1

theorem uniformWorks : DetUpper.Works 3 3 1 8 (fun _ => uniform) decode := by
  intro x fit
  have a := fit 0 (by decide)
  have b := fit 1 (by decide)
  have c := fit 2 (by decide)
  have all : ∀ a b c : Fin 4,
      let y := decode ((uniform a.val+uniform b.val+uniform c.val)%8)
      a.val+b.val+c.val ≤ y+1 ∧ y ≤ a.val+b.val+c.val+1 := by decide
  simpa only [Counting.count,Nat.zero_add] using
    all ⟨x 0,by omega⟩ ⟨x 1,by omega⟩ ⟨x 2,by omega⟩

theorem grid_size {k : Nat} (h : TwoBit.Grid 3 3 1 k) : k=10 := by
  obtain ⟨_,a,g,ha,hg,rfl,cap,_⟩ := h
  have act : a=3 := by omega
  subst a
  have step : g=1 := by omega
  subst g
  decide

theorem ten : TwoBit.Grid 3 3 1 10 := by
  exact TwoBit.grid 3 3 1 3 1 (by decide) (by decide) (by decide)

theorem separation :
    Register.Feasible 3 3 1 (2^3) ∧ TwoBit.Grid 3 3 1 10 ∧
    ∀ k w, TwoBit.Grid 3 3 1 k → k ≤ 2^w → 4 ≤ w := by
  refine ⟨feasible,ten,?_⟩
  intro k w h cap
  have n := grid_size h
  by_cases enough : 4≤w
  · exact enough
  have small := Nat.pow_le_pow_right (show 0<2 by decide) (show w≤3 by omega)
  omega

#print axioms mixedWorks
#print axioms uniformWorks
#print axioms separation
end OneNecessary

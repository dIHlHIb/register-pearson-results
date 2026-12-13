import SlopeCover

/-! A cell size r+1 with c nonzero levels. The line aj+bq=P
    supports the discrete row bound q = floor(N/(j+1)) at (r,c).
    A one-level cap increases the residual range by jump. -/
namespace Slope

structure Corner (N : Nat) where
  c : Nat
  r : Nat
  jump : Nat
  a : Nat
  b : Nat
  levels : 2 ≤ c
  factor : (r+1)*c+jump=N+1
  positive : 0 < jump
  fits : jump ≤ r+1
  apos : 0 < a
  bpos : 0 < b
  cheap : b ≤ a*jump
  support : ∀ j : Nat, j≤N → a*r+b*c ≤ a*j+b*(N/(j+1))

def Corner.P {N : Nat} (p : Corner N) := p.a*p.r + p.b*p.c

end Slope

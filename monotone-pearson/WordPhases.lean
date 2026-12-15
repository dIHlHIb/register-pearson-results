import WordOctic
namespace TripleSearch

namespace Phase

/- k/n is the budget ratio. Scores and supporting lines are in units
of 1/(100000*n). All comparisons in this file are homogeneous. -/
variable {k n a b c i e m p h : Int}

def middle (k n : Int) := min (50000*k) (62500*n)

theorem interiorEliminated (pos : 0<k) (d : 0<n)
    (t : i≤50000*k) (s : i≤34634*n+17494*k) (u : i≤62127*n)
    (l : k≤n → 52600*k≤a)
    (r : n≤k → 50*k≤59*n → 325000*(k-n)≤9*(a-52600*n)) :
    i<max a (middle k n) := by
  unfold middle
  by_cases h₁ : k≤n
  · have := l h₁; omega
  by_cases h₂ : 50*k≤59*n
  · have := r (by omega) h₂; omega
  omega

theorem blockEliminated (pos : 0<k)
    (t : b≤52000*k) (s : b≤12467*n+39150*k)
    (u : b≤36855*n+17465*k) (v : b≤64479*n+2537*k)
    (l : k≤n → 52600*k≤a)
    (r : n≤k → 50*k≤59*n → 325000*(k-n)≤9*(a-52600*n))
    (f : 5*n≤4*k → 2*k≤3*n → 32931*n+22368*k≤a)
    (g : 3*n≤2*k → 50*k≤91*n → 36875*(k*2-3*n)≤8*(a-66400*n))
    (p0 : 91*n≤50*k → 69358*n≤a)
    (stop : 10*k≤19*n) :
    b<max a (middle k n) := by
  unfold middle
  by_cases h₁ : k≤n
  · have := l h₁; omega
  by_cases h₂ : 50*k≤59*n
  · have := r (by omega) h₂; omega
  by_cases h₃ : 4*k≤5*n
  · omega
  by_cases h₄ : 2*k≤3*n
  · have := f (by omega) h₄; omega
  by_cases h₅ : 50*k≤91*n
  · have := g (by omega) h₅; omega
  have := p0 (by omega); omega

theorem first (pos : 0<k) (d : 0<n) (stop : 4*k≤5*n)
    (l : k≤n → 52600*k≤a)
    (r : n≤k → 50*k≤59*n → 325000*(k-n)≤9*(a-52600*n))
    (upper : a≤e) (cap : e≤29904*n+24803*k)
    (sharp : 59*n≤50*k → 5*k≤6*n → a=e) :
    (middle k n≤a ↔ 50000*k≤e) ∧ (a≤middle k n ↔ e≤50000*k) := by
  unfold middle
  by_cases x : k≤n
  · have := l x; omega
  by_cases y : 50*k≤59*n
  · have := r (by omega) y; omega
  by_cases z : 5*k≤6*n
  · have := sharp (by omega) z; omega
  omega

theorem second (d : 0<n) (start : 5*n≤4*k) (stop : 50*k≤91*n)
    (sharp : 2*k≤3*n → a=m) (bound : 32931*n+22368*k≤m)
    (g : 3*n≤2*k → 36875*(k*2-3*n)≤8*(a-66400*n)) :
    (middle k n≤a ↔ 62500*n≤m) ∧ (a≤middle k n ↔ m≤62500*n) := by
  unfold middle
  by_cases x : 2*k≤3*n
  · have := sharp x; omega
  have := g (by omega); omega

theorem third (d : 0<n) (start : 91*n≤50*k)
    (plateau : a=p) (low : 69358*n≤p) (high : p≤69359*n)
    (bound : 64478*n+2536*k≤h) (cap : h≤64479*n+2537*k)
    (upper : b≤h)
    (sharp : 19*n≤10*k → 25*k≤49*n → b=h)
    (after : 49*n≤25*k → 69400*n≤b) :
    middle k n<a ∧ (a≤b ↔ p≤h) ∧ (b≤a ↔ h≤p) := by
  unfold middle
  by_cases x : 10*k≤19*n
  · omega
  by_cases y : 25*k≤49*n
  · have := sharp (by omega) y; omega
  have := after (by omega); omega

#print axioms interiorEliminated
#print axioms blockEliminated
#print axioms first
#print axioms second
#print axioms third
end Phase
end TripleSearch

import ThreeSupport
namespace TripleSearch.Lag

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem allCharts : remaining.all (fun p => control p false && control p true)=true := by
  decide +kernel

theorem dominant (p : Quadratic) (mem : p∈remaining) (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    ∃ q ∈ champions, p.test x y≤q.test x y :=
  upperFrom p x y hx hy (List.all_eq_true.mp allCharts p mem)

#print axioms allCharts
#print axioms dominant
end TripleSearch.Lag

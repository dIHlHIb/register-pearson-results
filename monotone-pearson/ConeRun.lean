import ConeData
namespace TripleSearch.Frame

/-- Execute the checker without importing any result as an axiom.
    The checker soundness theorem is in ConeCheck. -/
def checkSpectrum (s : Spectrum) (n : Nat) : IO Unit := do
  if (tests s).length != n || !testAll s then
    throw (IO.userError "spectral inequality rejected")
  IO.println s!"Verified {n} interval inequalities"

#eval checkSpectrum contrast 84
#eval checkSpectrum adjacent 90

end TripleSearch.Frame

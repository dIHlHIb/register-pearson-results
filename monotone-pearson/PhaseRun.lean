import PhaseGrid
namespace TripleSearch.Frame.Phase

#eval show IO Unit from do
  if !intervalCheck band then throw (IO.userError "tail comparison rejected")
  IO.println "Verified the frequency envelope for long segments"

#eval show IO Unit from do
  let gap := minGap N
  if gap != 16756 then throw (IO.userError s!"Unexpected minimum overlap {gap}")
  IO.println "Verified 8192 intervals for all lengths through 640"

end TripleSearch.Frame.Phase

import MajorityLog
namespace TripleSearch.Frame

#eval show IO Unit from do
  if !fiveCheck then throw (IO.userError "five-site entropy certificate failed")
  if !threeCheck then throw (IO.userError "three-site entropy certificate failed")
  IO.println "Verified both majority entropy certificates"

end TripleSearch.Frame

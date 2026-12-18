import MomentMiddle
namespace TripleSearch.Frame

#eval show IO Unit from do
  if !momentPass then throw (IO.userError "moment certificate failed")
  IO.println "Verified 378 forward differences"

#eval show IO Unit from do
  if !allMiddle then throw (IO.userError "subset polynomial certificate failed")
  IO.println "Verified all support cuts for lengths 9 through 19"

end TripleSearch.Frame

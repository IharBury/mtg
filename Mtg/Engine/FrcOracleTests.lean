import Mtg.Engine.OracleData

/-!
# Reality Fracture Commander rulings

Every FRC judge comment is in `uniqueOracleRulings`. Full FRC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`, and gameplay checks live in
`Mtg.Engine.Tests.RealityFractureCommander`.
-/

namespace Mtg.Engine.FrcRulingTests

open Mtg.Engine

#guard uniqueFrcOracleRulingCount == 180
#guard uniqueFrcOracleRulings.all (fun r => r.sets.any (· == "frc"))

end Mtg.Engine.FrcRulingTests

import Mtg.Engine.OracleData

/-!
# `#guard`-Free Oracle Ruling Lookup Helpers (`Mtg.Engine.Tests.RulingLookup`)

Provides `fraRuling`, `trkRuling`, and `trcRuling` without pulling in any
`#guard`-bearing ruling test modules, decoupling FRA, TRK, and TRC card and
ruling test suites from `FraOracleTests3`, `TrkOracleTests`, and `TrcOracleTests`.
-/

namespace Mtg.Engine.FraRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def fraRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FraRulingTests

namespace Mtg.Engine.TrkRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def trkRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TrkRulingTests

namespace Mtg.Engine.TrcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def trcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TrcRulingTests

namespace Mtg.Engine.SdsRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def sdsRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SdsRulingTests

namespace Mtg.Engine.MbcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mbcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MbcRulingTests

namespace Mtg.Engine.MbaRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mbaRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MbaRulingTests

namespace Mtg.Engine.SpgRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def spgRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SpgRulingTests

namespace Mtg.Engine.SlzRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def slzRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SlzRulingTests

namespace Mtg.Engine.PrmRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def prmRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.PrmRulingTests

namespace Mtg.Engine.MscRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mscRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MscRulingTests

namespace Mtg.Engine.MarRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def marRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MarRulingTests

namespace Mtg.Engine.SosRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def sosRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SosRulingTests

namespace Mtg.Engine.SocRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def socRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SocRulingTests

namespace Mtg.Engine.SoaRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def soaRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SoaRulingTests

namespace Mtg.Engine.TmtRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tmtRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TmtRulingTests

namespace Mtg.Engine.TmcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tmcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TmcRulingTests

namespace Mtg.Engine.PzaRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def pzaRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.PzaRulingTests

namespace Mtg.Engine.EclRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eclRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.EclRulingTests

namespace Mtg.Engine.EccRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eccRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.EccRulingTests

namespace Mtg.Engine.TlaRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tlaRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TlaRulingTests

namespace Mtg.Engine.TleRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tleRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TleRulingTests

namespace Mtg.Engine.SpmRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def spmRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SpmRulingTests

namespace Mtg.Engine.SpeRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def speRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SpeRulingTests

namespace Mtg.Engine.Om1RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def om1Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.Om1RulingTests

namespace Mtg.Engine.OmbRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def ombRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OmbRulingTests

namespace Mtg.Engine.EoeRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eoeRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.EoeRulingTests

namespace Mtg.Engine.EocRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eocRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.EocRulingTests

namespace Mtg.Engine.EosRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eosRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.EosRulingTests

namespace Mtg.Engine.FinRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def finRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FinRulingTests

namespace Mtg.Engine.FicRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def ficRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FicRulingTests

namespace Mtg.Engine.FcaRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def fcaRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FcaRulingTests

namespace Mtg.Engine.TdmRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tdmRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TdmRulingTests

namespace Mtg.Engine.TdcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def tdcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.TdcRulingTests

namespace Mtg.Engine.DftRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def dftRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.DftRulingTests

namespace Mtg.Engine.DrcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def drcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.DrcRulingTests

namespace Mtg.Engine.InrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def inrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.InrRulingTests

namespace Mtg.Engine.J25RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def j25Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.J25RulingTests

namespace Mtg.Engine.FdnRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def fdnRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FdnRulingTests

namespace Mtg.Engine.FdcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def fdcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.FdcRulingTests

namespace Mtg.Engine.Mb2RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mb2Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.Mb2RulingTests

namespace Mtg.Engine.Eb2RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def eb2Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.Eb2RulingTests

namespace Mtg.Engine.DskRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def dskRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.DskRulingTests

namespace Mtg.Engine.DscRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def dscRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.DscRulingTests

namespace Mtg.Engine.BlbRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def blbRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BlbRulingTests

namespace Mtg.Engine.BlcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def blcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BlcRulingTests

namespace Mtg.Engine.AcrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def acrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.AcrRulingTests

namespace Mtg.Engine.M3cRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def m3cRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.M3cRulingTests

namespace Mtg.Engine.Mh3RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mh3Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.Mh3RulingTests

namespace Mtg.Engine.OtjRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def otjRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OtjRulingTests

namespace Mtg.Engine.OtpRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def otpRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OtpRulingTests

namespace Mtg.Engine.OtcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def otcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OtcRulingTests

namespace Mtg.Engine.BigRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def bigRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BigRulingTests

namespace Mtg.Engine.PipRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def pipRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.PipRulingTests

namespace Mtg.Engine.MkmRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mkmRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MkmRulingTests

namespace Mtg.Engine.CluRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def cluRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.CluRulingTests

namespace Mtg.Engine.MkcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mkcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MkcRulingTests

namespace Mtg.Engine.RvrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def rvrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.RvrRulingTests

namespace Mtg.Engine.LccRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def lccRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.LccRulingTests

namespace Mtg.Engine.LciRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def lciRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.LciRulingTests

namespace Mtg.Engine.RexRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def rexRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.RexRulingTests

namespace Mtg.Engine.LtrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def ltrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.LtrRulingTests

namespace Mtg.Engine.LtcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def ltcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.LtcRulingTests

namespace Mtg.Engine.WhoRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def whoRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.WhoRulingTests

namespace Mtg.Engine.WoeRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def woeRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.WoeRulingTests

namespace Mtg.Engine.WocRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def wocRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.WocRulingTests

namespace Mtg.Engine.WotRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def wotRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.WotRulingTests

namespace Mtg.Engine.CmmRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def cmmRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.CmmRulingTests

namespace Mtg.Engine.MatRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def matRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MatRulingTests

namespace Mtg.Engine.MocRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mocRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MocRulingTests

namespace Mtg.Engine.MulRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def mulRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MulRulingTests

namespace Mtg.Engine.MomRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def momRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.MomRulingTests

namespace Mtg.Engine.SisRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def sisRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SisRulingTests

namespace Mtg.Engine.SirRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def sirRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.SirRulingTests

namespace Mtg.Engine.OneRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def oneRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OneRulingTests

namespace Mtg.Engine.OncRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def oncRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.OncRulingTests

namespace Mtg.Engine.DmrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def dmrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.DmrRulingTests

namespace Mtg.Engine.J22RulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def j22Ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.J22RulingTests

namespace Mtg.Engine.BroRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def broRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BroRulingTests

namespace Mtg.Engine.BrrRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def brrRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BrrRulingTests

namespace Mtg.Engine.BrcRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def brcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BrcRulingTests

namespace Mtg.Engine.BotRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def botRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

end Mtg.Engine.BotRulingTests

namespace Mtg.Engine

/-- Check a batch of `(rulingId, expectedSubstring)` assertions against `uniqueOracleRulings`,
returning the first failing `(rulingId, expectedSubstring)` or `none` when all pass. -/
def checkRulingComments (checks : Array (Nat × String)) : Option (Nat × String) :=
  checks.find? fun (id, sub) =>
    if id == 0 then true
    else match uniqueOracleRulings[id - 1]? with
      | some r => !r.comment.contains sub
      | none => true

/-- Check a batch of `(rulingId, expectedFullComment)` exact-equality assertions against
`uniqueOracleRulings`, returning the first failing entry or `none` when all pass. -/
def checkRulingCommentsExact (checks : Array (Nat × String)) : Option (Nat × String) :=
  checks.find? fun (id, expected) =>
    if id == 0 then true
    else match uniqueOracleRulings[id - 1]? with
      | some r => r.comment != expected
      | none => true

end Mtg.Engine

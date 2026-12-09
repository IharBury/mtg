import Mtg.Engine.OracleData
import Mtg.Engine.Tests.OracleDataGuards
import Mtg.Engine.OracleRulingTests
import Mtg.Engine.OracleRulingTests2
import Mtg.Engine.OracleRulingTests2b
import Mtg.Engine.OracleRulingTests3
import Mtg.Engine.OracleRulingTests4
import Mtg.Engine.MshOracleTests
import Mtg.Engine.MshOracleTests1b
import Mtg.Engine.MshOracleTests1c
import Mtg.Engine.MshOracleTests1d
import Mtg.Engine.MshOracleTests2
import Mtg.Engine.MshOracleTests3
import Mtg.Engine.MshOracleTests4
import Mtg.Engine.MshOracleTests5
import Mtg.Engine.MshOracleTests6
import Mtg.Engine.FraOracleTests
import Mtg.Engine.FraOracleTests2
import Mtg.Engine.FraOracleTests3
import Mtg.Engine.FraOracleTests4
import Mtg.Engine.FraOracleTests5
import Mtg.Engine.FraOracleTests6
import Mtg.Engine.FraOracleTests7
import Mtg.Engine.FraCardTests
import Mtg.Engine.FraCardTests2
import Mtg.Engine.FraCardTests3
import Mtg.Engine.FraOracleTests8
import Mtg.Engine.FrcOracleTests
import Mtg.Engine.TrkOracleTests
import Mtg.Engine.TrkOracleTests2
import Mtg.Engine.TrcOracleTests
import Mtg.Engine.TrcOracleTests2
import Mtg.Engine.SdsOracleTests
import Mtg.Engine.SdsOracleTests2
import Mtg.Engine.SdsOracleTests3
import Mtg.Engine.MbcOracleTests
import Mtg.Engine.MbcOracleTests2
import Mtg.Engine.MbcOracleTests3
import Mtg.Engine.MbcOracleTests4
import Mtg.Engine.MbaOracleTests
import Mtg.Engine.MbaOracleTests2
import Mtg.Engine.MbaOracleTests3
import Mtg.Engine.SpgOracleTests
import Mtg.Engine.SpgOracleTests2
import Mtg.Engine.SpgOracleTests3
import Mtg.Engine.SpgOracleTests4
import Mtg.Engine.SlzOracleTests
import Mtg.Engine.SlzOracleTests2
import Mtg.Engine.SlzOracleTests3
import Mtg.Engine.SlzOracleTests4
import Mtg.Engine.PrmOracleTests
import Mtg.Engine.PrmOracleTests2
import Mtg.Engine.MscOracleTests
import Mtg.Engine.MscOracleTests2
import Mtg.Engine.MscOracleTests3
import Mtg.Engine.MscOracleTests4
import Mtg.Engine.MarOracleTests
import Mtg.Engine.MarOracleTests2
import Mtg.Engine.MarOracleTests3
import Mtg.Engine.SosOracleTests
import Mtg.Engine.SosOracleTests2
import Mtg.Engine.SosOracleTests3
import Mtg.Engine.SocOracleTests
import Mtg.Engine.SocOracleTests2
import Mtg.Engine.SocOracleTests3
import Mtg.Engine.SoaOracleTests
import Mtg.Engine.SoaOracleTests2
import Mtg.Engine.SoaOracleTests3
import Mtg.Engine.CatalogModelTestsA
import Mtg.Engine.CatalogModelTestsB
import Mtg.Engine.CatalogModelTestsC

/-!
# Unique Oracle rulings

Facade for the ruling table and the HOB/HOC, MSH, FRA, FRC, TRK, TRC, SDS, MBC, MBA, SPG, SLZ, PRM, MSC, MAR, SOS, SOC, and SOA checks.
Importing this module still loads every ruling test.
-/

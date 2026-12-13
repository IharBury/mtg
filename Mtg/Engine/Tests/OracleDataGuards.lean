import Std.Data.HashSet
import Mtg.Engine.OracleData

/-!
# Oracle ruling table invariants

Relocated out of precompiled `Mtg.Engine.OracleData` so `OracleData` remains
zero-dependency and compiles immediately in parallel with `CardModel`.
-/

namespace Mtg.Engine.Tests.OracleDataGuards

open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueHobHocOracleRulingCount == 359
#guard uniqueMshOracleRulingCount == 376
#guard uniqueFraOracleRulingCount == 178
#guard uniqueFrcOracleRulingCount == 180
#guard uniqueTrkOracleRulingCount == 302
#guard uniqueTrcOracleRulingCount == 467
#guard uniqueSdsOracleRulingCount == 99
#guard uniqueMbcOracleRulingCount == 199
#guard uniqueMbaOracleRulingCount == 45
#guard uniqueSpgOracleRulingCount == 428
#guard uniqueSlzOracleRulingCount == 261
#guard uniquePrmOracleRulingCount == 84
#guard uniqueMscOracleRulingCount == 612
#guard uniqueMarOracleRulingCount == 314
#guard uniqueSosOracleRulingCount == 235
#guard uniqueSocOracleRulingCount == 826
#guard uniqueSoaOracleRulingCount == 155
#guard uniqueTmtOracleRulingCount == 167
#guard uniqueTmcOracleRulingCount == 155
#guard uniquePzaOracleRulingCount == 73
#guard uniqueEclOracleRulingCount == 300
#guard uniqueEccOracleRulingCount == 340
#guard uniqueTlaOracleRulingCount == 277
#guard uniqueTleOracleRulingCount == 320
#guard uniqueSpmOracleRulingCount == 123
#guard uniqueSpeOracleRulingCount == 14
#guard uniqueOm1OracleRulingCount == 119
#guard uniqueOmbOracleRulingCount == 118
#guard uniqueEoeOracleRulingCount == 257
#guard uniqueEocOracleRulingCount == 291
#guard uniqueEosOracleRulingCount == 73
#guard uniqueFinOracleRulingCount == 392
#guard uniqueFicOracleRulingCount == 704
#guard uniqueFcaOracleRulingCount == 231
#guard uniqueTdmOracleRulingCount == 215
#guard uniqueTdcOracleRulingCount == 675
#guard uniqueOracleRulings[0]!.id == 1
#guard uniqueOracleRulings.back!.id == 6654
#guard uniqueHobHocOracleRulings[0]!.id == 1
#guard uniqueHobHocOracleRulings.back!.id == 359
#guard (uniqueOracleRulings.map (·.id)).toList ==
  (List.range uniqueOracleRulingCount).map (· + 1)
#guard
  (uniqueOracleRulings.foldl
    (init := (Std.HashSet.emptyWithCapacity uniqueOracleRulingCount : Std.HashSet String))
    fun seen r => seen.insert r.comment).size == uniqueOracleRulingCount
#guard uniqueOracleRulings.all (fun r => !r.cards.isEmpty)
#guard uniqueOracleRulings.all (fun r => !r.sets.isEmpty)
#guard uniqueHobHocOracleRulings.all (fun r =>
  r.sets.any (fun s => s == "hob" || s == "hoc"))
#guard uniqueMshOracleRulings.all (fun r => r.sets.any (· == "msh"))
#guard uniqueFraOracleRulings.all (fun r => r.sets.any (· == "fra"))
#guard uniqueFrcOracleRulings.all (fun r => r.sets.any (· == "frc"))
#guard uniqueTrkOracleRulings.all (fun r => r.sets.any (· == "trk"))
#guard uniqueTrcOracleRulings.all (fun r => r.sets.any (· == "trc"))
#guard uniqueSdsOracleRulings.all (fun r => r.sets.any (· == "sds"))
#guard uniqueMbcOracleRulings.all (fun r => r.sets.any (· == "mbc"))
#guard uniqueMbaOracleRulings.all (fun r => r.sets.any (· == "mba"))
#guard uniqueSpgOracleRulings.all (fun r => r.sets.any (· == "spg"))
#guard uniqueSlzOracleRulings.all (fun r => r.sets.any (· == "slz"))
#guard uniquePrmOracleRulings.all (fun r => r.sets.any (· == "prm"))
#guard uniqueMscOracleRulings.all (fun r => r.sets.any (· == "msc"))
#guard uniqueMarOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard uniqueSosOracleRulings.all (fun r => r.sets.any (· == "sos"))
#guard uniqueSocOracleRulings.all (fun r => r.sets.any (· == "soc"))
#guard uniqueSoaOracleRulings.all (fun r => r.sets.any (· == "soa"))
#guard uniqueTmtOracleRulings.all (fun r => r.sets.any (· == "tmt"))
#guard uniqueTmcOracleRulings.all (fun r => r.sets.any (· == "tmc"))
#guard uniquePzaOracleRulings.all (fun r => r.sets.any (· == "pza"))
#guard uniqueEclOracleRulings.all (fun r => r.sets.any (· == "ecl"))
#guard uniqueEccOracleRulings.all (fun r => r.sets.any (· == "ecc"))
#guard uniqueTlaOracleRulings.all (fun r => r.sets.any (· == "tla"))
#guard uniqueTleOracleRulings.all (fun r => r.sets.any (· == "tle"))
#guard uniqueSpmOracleRulings.all (fun r => r.sets.any (· == "spm"))
#guard uniqueSpeOracleRulings.all (fun r => r.sets.any (· == "spe"))
#guard uniqueOm1OracleRulings.all (fun r => r.sets.any (· == "om1"))
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "omb"))
#guard uniqueEoeOracleRulings.all (fun r => r.sets.any (· == "eoe"))
#guard uniqueEocOracleRulings.all (fun r => r.sets.any (· == "eoc"))
#guard uniqueEosOracleRulings.all (fun r => r.sets.any (· == "eos"))
#guard uniqueFinOracleRulings.all (fun r => r.sets.any (· == "fin"))
#guard uniqueFicOracleRulings.all (fun r => r.sets.any (· == "fic"))
#guard uniqueFcaOracleRulings.all (fun r => r.sets.any (· == "fca"))
#guard uniqueTdmOracleRulings.all (fun r => r.sets.any (· == "tdm"))
#guard uniqueTdcOracleRulings.all (fun r => r.sets.any (· == "tdc"))
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "msh"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "fra"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "fra"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "trk"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "trk"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "trk"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "trk"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "trc"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "trc"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "trc"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "trc"))).size == 40
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "trc"))).size == 47
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "sds"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "sds"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "sds"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "sds"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "sds"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "sds"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "mbc"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "mbc"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "mbc"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "mbc"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "mbc"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "mbc"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "mbc"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "mba"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "mba"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "spg"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "spg"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "spg"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "spg"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "spg"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "spg"))).size == 53
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "spg"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "spg"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "spg"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "slz"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "slz"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "slz"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "slz"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "slz"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "slz"))).size == 35
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "slz"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "slz"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "slz"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "slz"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "prm"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "prm"))).size == 45
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "prm"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "prm"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "prm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "prm"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "prm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "prm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "prm"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "prm"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "prm"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "msc"))).size == 27
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "msc"))).size == 30
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "msc"))).size == 21
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "msc"))).size == 61
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "msc"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "msc"))).size == 135
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "msc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "msc"))).size == 44
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "msc"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "msc"))).size == 46
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "msc"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "msc"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "mar"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "mar"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "mar"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "mar"))).size == 16
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "mar"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "mar"))).size == 28
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "mar"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "mar"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "mar"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "mar"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "mar"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "mar"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "mar"))).size == 36
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "sos"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "sos"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "sos"))).size == 26
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "sos"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "sos"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "sos"))).size == 21
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "sos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "sos"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "sos"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "sos"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "sos"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "sos"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "sos"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "sos"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "soc"))).size == 49
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "soc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "soc"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "soc"))).size == 56
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "soc"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "soc"))).size == 123
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "soc"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "soc"))).size == 47
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "soc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "soc"))).size == 77
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "soc"))).size == 45
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "soc"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "soc"))).size == 124
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "soc"))).size == 49
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "soc"))).size == 41
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "soa"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "soa"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "soa"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "soa"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "soa"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "soa"))).size == 37
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "soa"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "soa"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "soa"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "soa"))).size == 39
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "soa"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "soa"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "soa"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "soa"))).size == 44
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "soa"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "soa"))).size == 37
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tmt"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tmt"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tmt"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tmt"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tmt"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tmt"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tmt"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tmt"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tmt"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tmt"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tmt"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tmt"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tmt"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tmt"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tmt"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tmt"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tmt"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tmc"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tmc"))).size == 24
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tmc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tmc"))).size == 41
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tmc"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tmc"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tmc"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tmc"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tmc"))).size == 43
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tmc"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tmc"))).size == 40
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tmc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "tmc"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "pza"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "pza"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "pza"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "pza"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "pza"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "pza"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "pza"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "pza"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "pza"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "pza"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "pza"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "pza"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "pza"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "ecl"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "ecl"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "ecl"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "ecl"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "ecl"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "ecl"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "ecl"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "ecl"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "ecl"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "ecl"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "ecl"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "ecl"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "ecl"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "ecl"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "ecl"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "ecl"))).size == 27
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "ecl"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "ecl"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "ecl"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "ecl"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "ecc"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "ecc"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "ecc"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "ecc"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "ecc"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "ecc"))).size == 56
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "ecc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "ecc"))).size == 35
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "ecc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "ecc"))).size == 27
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "ecc"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "ecc"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "ecc"))).size == 61
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "ecc"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "ecc"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "ecc"))).size == 85
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "ecc"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "ecc"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "ecc"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "ecc"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "ecc"))).size == 27
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tla"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tla"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tla"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tla"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tla"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tla"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tla"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tla"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tla"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tla"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tla"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tla"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tla"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tla"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tla"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tla"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tla"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "tla"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "tla"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "tla"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "tla"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "tla"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tle"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tle"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tle"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tle"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tle"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tle"))).size == 28
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tle"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tle"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tle"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tle"))).size == 16
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tle"))).size == 28
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tle"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tle"))).size == 40
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tle"))).size == 44
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tle"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tle"))).size == 48
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tle"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "tle"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "tle"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "tle"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "tle"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "tle"))).size == 16
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "tle"))).size == 38
#guard (uniqueFraOracleRulings.filter (fun r => r.id ≥ 729)).size == 165
#guard (uniqueTrkOracleRulings.filter (fun r => r.id ≥ 1058)).size == 272
#guard (uniqueTrcOracleRulings.filter (fun r => r.id ≥ 1330)).size == 365
#guard (uniqueSdsOracleRulings.filter (fun r => r.id ≥ 1695)).size == 83
#guard (uniqueMbcOracleRulings.filter (fun r => r.id ≥ 1778)).size == 146
#guard (uniqueMbaOracleRulings.filter (fun r => r.id ≥ 1924)).size == 40
#guard (uniqueSpgOracleRulings.filter (fun r => r.id ≥ 1964)).size == 358
#guard (uniqueSlzOracleRulings.filter (fun r => r.id ≥ 2322)).size == 196
#guard (uniquePrmOracleRulings.filter (fun r => r.id ≥ 2518)).size == 28
#guard (uniqueMscOracleRulings.filter (fun r => r.id ≥ 2546)).size == 366
#guard (uniqueMarOracleRulings.filter (fun r => r.id ≥ 2912)).size == 228
#guard (uniqueSosOracleRulings.filter (fun r => r.id ≥ 3140)).size == 167
#guard (uniqueSocOracleRulings.filter (fun r => r.id ≥ 3307)).size == 535
#guard (uniqueSoaOracleRulings.filter (fun r => r.id ≥ 3842)).size == 57
#guard (uniqueTmtOracleRulings.filter (fun r => r.id ≥ 3899)).size == 133
#guard (uniqueTmcOracleRulings.filter (fun r => r.id ≥ 4032)).size == 87
#guard (uniquePzaOracleRulings.filter (fun r => r.id ≥ 4119)).size == 52
#guard (uniqueEclOracleRulings.filter (fun r => r.id ≥ 4171)).size == 231
#guard (uniqueEccOracleRulings.filter (fun r => r.id ≥ 4402)).size == 185
#guard (uniqueTlaOracleRulings.filter (fun r => r.id ≥ 4587)).size == 218
#guard (uniqueTleOracleRulings.filter (fun r => r.id ≥ 4805)).size == 171
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "spm"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "spm"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "spm"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "spm"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "spm"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "spm"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "spm"))).size == 6
#guard (uniqueSpmOracleRulings.filter (fun r => r.id ≥ 4976)).size == 68
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "spe"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "spe"))).size == 1
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "om1"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "om1"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "om1"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "om1"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "om1"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "om1"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "om1"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "om1"))).size == 76
#guard (uniqueOm1OracleRulings.filter (fun r => r.id ≥ 5052)).size == 43
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "omb"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "omb"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "omb"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "omb"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "omb"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "omb"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "omb"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "omb"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "omb"))).size == 118
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "omb"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "omb"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "omb"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "omb"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "omb"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "omb"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "omb"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "omb"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "omb"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "omb"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "omb"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "omb"))).size == 5
#guard (uniqueOmbOracleRulings.filter (fun r => r.sets.all (· == "omb"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "eoe"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "eoe"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "eoe"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "eoe"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "eoe"))).size == 29
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "eoe"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "eoe"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "eoe"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "eoe"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "eoe"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "eoe"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "eoe"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "eoe"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "eoe"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "eoe"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "eoe"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "eoe"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "eoe"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "eoe"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "eoe"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "eoe"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "eoe"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "eoe"))).size == 3
#guard (uniqueEoeOracleRulings.filter (fun r => r.id ≥ 5095)).size == 200
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "eoc"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "eoc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "eoc"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "eoc"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "eoc"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "eoc"))).size == 80
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "eoc"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "eoc"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "eoc"))).size == 28
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "eoc"))).size == 30
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "eoc"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "eoc"))).size == 49
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "eoc"))).size == 21
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "eoc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "eoc"))).size == 69
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "eoc"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "eoc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "eoc"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "eoc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "eoc"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "eoc"))).size == 53
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "eoc"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "eoc"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "eoc"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "eoc"))).size == 21
#guard (uniqueEocOracleRulings.filter (fun r => r.id ≥ 5295)).size == 126
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "eos"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "eos"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "eos"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "eos"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "eos"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "eos"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "eos"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "eos"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "eos"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "eos"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "eos"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "eos"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "eos"))).size == 2
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "fin"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "fin"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "fin"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "fin"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "fin"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "fin"))).size == 24
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "fin"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "fin"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "fin"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "fin"))).size == 24
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "fin"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "fin"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "fin"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "fin"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "fin"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "fin"))).size == 40
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "fin"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "fin"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "fin"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "fin"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "fin"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "fin"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "fin"))).size == 16
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "fin"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "fin"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "fin"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "fin"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "fin"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoc") && r.sets.any (· == "fin"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eos") && r.sets.any (· == "fin"))).size == 1
#guard (uniqueFinOracleRulings.filter (fun r => r.id ≥ 5471)).size == 296
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "fic"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "fic"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "fic"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "fic"))).size == 41
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "fic"))).size == 29
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "fic"))).size == 130
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "fic"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "fic"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "fic"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "fic"))).size == 78
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "fic"))).size == 33
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "fic"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "fic"))).size == 183
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "fic"))).size == 46
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "fic"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "fic"))).size == 142
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "fic"))).size == 30
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "fic"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "fic"))).size == 49
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "fic"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "fic"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "fic"))).size == 62
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "fic"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "fic"))).size == 24
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "fic"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spe") && r.sets.any (· == "fic"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "fic"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "fic"))).size == 21
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "fic"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoc") && r.sets.any (· == "fic"))).size == 60
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eos") && r.sets.any (· == "fic"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fin") && r.sets.any (· == "fic"))).size == 74
#guard (uniqueFicOracleRulings.filter (fun r => r.id ≥ 5767)).size == 310
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "fca"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "fca"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "fca"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "fca"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "fca"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "fca"))).size == 16
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "fca"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "fca"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "fca"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "fca"))).size == 31
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "fca"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "fca"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "fca"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "fca"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "fca"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "fca"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "fca"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "fca"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "fca"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "fca"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "fca"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "fca"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "fca"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "fca"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "fca"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spe") && r.sets.any (· == "fca"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "fca"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "fca"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "fca"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoc") && r.sets.any (· == "fca"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eos") && r.sets.any (· == "fca"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fin") && r.sets.any (· == "fca"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fic") && r.sets.any (· == "fca"))).size == 22
#guard (uniqueFcaOracleRulings.filter (fun r => r.id ≥ 6077)).size == 116

#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tdm"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tdm"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tdm"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tdm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tdm"))).size == 12
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tdm"))).size == 14
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tdm"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tdm"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tdm"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tdm"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tdm"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tdm"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tdm"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tdm"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tdm"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tdm"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tdm"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "tdm"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "tdm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "tdm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "tdm"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "tdm"))).size == 4
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "tdm"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "tdm"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "tdm"))).size == 5
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spe") && r.sets.any (· == "tdm"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "tdm"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "tdm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "tdm"))).size == 6
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoc") && r.sets.any (· == "tdm"))).size == 2
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eos") && r.sets.any (· == "tdm"))).size == 1
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fin") && r.sets.any (· == "tdm"))).size == 17
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fic") && r.sets.any (· == "tdm"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fca") && r.sets.any (· == "tdm"))).size == 3
#guard (uniqueTdmOracleRulings.filter (fun r => r.id ≥ 6193)).size == 165
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (fun s => s == "hob" || s == "hoc") &&
      r.sets.any (· == "tdc"))).size == 20
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msh") && r.sets.any (· == "tdc"))).size == 11
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fra") && r.sets.any (· == "tdc"))).size == 19
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "frc") && r.sets.any (· == "tdc"))).size == 41
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trk") && r.sets.any (· == "tdc"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "trc") && r.sets.any (· == "tdc"))).size == 115
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sds") && r.sets.any (· == "tdc"))).size == 7
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mbc") && r.sets.any (· == "tdc"))).size == 41
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mba") && r.sets.any (· == "tdc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spg") && r.sets.any (· == "tdc"))).size == 85
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "slz") && r.sets.any (· == "tdc"))).size == 42
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "prm") && r.sets.any (· == "tdc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "msc") && r.sets.any (· == "tdc"))).size == 115
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "mar") && r.sets.any (· == "tdc"))).size == 58
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "sos") && r.sets.any (· == "tdc"))).size == 22
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soc") && r.sets.any (· == "tdc"))).size == 187
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "soa") && r.sets.any (· == "tdc"))).size == 46
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmt") && r.sets.any (· == "tdc"))).size == 9
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tmc") && r.sets.any (· == "tdc"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "pza") && r.sets.any (· == "tdc"))).size == 10
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecl") && r.sets.any (· == "tdc"))).size == 25
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "ecc") && r.sets.any (· == "tdc"))).size == 74
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tla") && r.sets.any (· == "tdc"))).size == 15
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tle") && r.sets.any (· == "tdc"))).size == 42
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spm") && r.sets.any (· == "tdc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "spe") && r.sets.any (· == "tdc"))).size == 0
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "om1") && r.sets.any (· == "tdc"))).size == 8
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "omb") && r.sets.any (· == "tdc"))).size == 18
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoe") && r.sets.any (· == "tdc"))).size == 13
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eoc") && r.sets.any (· == "tdc"))).size == 56
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "eos") && r.sets.any (· == "tdc"))).size == 3
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fin") && r.sets.any (· == "tdc"))).size == 23
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fic") && r.sets.any (· == "tdc"))).size == 124
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "fca") && r.sets.any (· == "tdc"))).size == 32
#guard
  (uniqueOracleRulings.filter (fun r =>
    r.sets.any (· == "tdm") && r.sets.any (· == "tdc"))).size == 35
#guard (uniqueTdcOracleRulings.filter (fun r => r.id ≥ 6358)).size == 297

end Mtg.Engine.Tests.OracleDataGuards

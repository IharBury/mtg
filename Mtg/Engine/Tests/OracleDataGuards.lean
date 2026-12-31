import Std.Data.HashMap
import Std.Data.HashSet
import Mtg.Engine.OracleData

/-!
# Oracle ruling table invariants

Relocated out of precompiled `Mtg.Engine.OracleData` so `OracleData` remains
zero-dependency and compiles immediately in parallel with `CardModel`.
-/

namespace Mtg.Engine.Tests.OracleDataGuards

open Mtg.Engine

#guard uniqueOracleRulingCount == 16438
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
#guard uniqueDftOracleRulingCount == 95
#guard uniqueDrcOracleRulingCount == 301
#guard uniqueInrOracleRulingCount == 495
#guard uniqueJ25OracleRulingCount == 904
#guard uniqueFdnOracleRulingCount == 618
#guard uniqueFdcOracleRulingCount == 546
#guard uniqueMb2OracleRulingCount == 564
#guard uniqueEb2OracleRulingCount == 0
#guard uniqueDskOracleRulingCount == 269
#guard uniqueDscOracleRulingCount == 710
#guard uniqueBlbOracleRulingCount == 353
#guard uniqueBlcOracleRulingCount == 605
#guard uniqueAcrOracleRulingCount == 189
#guard uniqueM3cOracleRulingCount == 708
#guard uniqueMh3OracleRulingCount == 745
#guard uniqueOtjOracleRulingCount == 385
#guard uniqueOtpOracleRulingCount == 224
#guard uniqueOtcOracleRulingCount == 707
#guard uniqueBigOracleRulingCount == 86
#guard uniquePipOracleRulingCount == 549
#guard uniqueMkmOracleRulingCount == 304
#guard uniqueCluOracleRulingCount == 379
#guard uniqueMkcOracleRulingCount == 682
#guard uniqueRvrOracleRulingCount == 507
#guard uniqueLccOracleRulingCount == 768
#guard uniqueLciOracleRulingCount == 353
#guard uniqueRexOracleRulingCount == 85
#guard uniqueLtrOracleRulingCount == 333
#guard uniqueLtcOracleRulingCount == 758
#guard uniqueWhoOracleRulingCount == 542
#guard uniqueWoeOracleRulingCount == 290
#guard uniqueWocOracleRulingCount == 319
#guard uniqueWotOracleRulingCount == 151
#guard uniqueCmmOracleRulingCount == 1492
#guard uniqueMatOracleRulingCount == 156
#guard uniqueMocOracleRulingCount == 846
#guard uniqueMulOracleRulingCount == 268
#guard uniqueMomOracleRulingCount == 363
#guard uniqueSisOracleRulingCount == 112
#guard uniqueSirOracleRulingCount == 444
#guard uniqueOneOracleRulingCount == 232
#guard uniqueOncOracleRulingCount == 257
#guard uniqueDmrOracleRulingCount == 309
#guard uniqueJ22OracleRulingCount == 996
#guard uniqueBroOracleRulingCount == 225
#guard uniqueBrrOracleRulingCount == 137
#guard uniqueBrcOracleRulingCount == 318
#guard uniqueBotOracleRulingCount == 49
#guard uniqueOracleRulings[0]!.id == 1
#guard uniqueOracleRulings.back!.id == 16438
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
#guard uniqueDftOracleRulings.all (fun r => r.sets.any (· == "dft"))
#guard uniqueDrcOracleRulings.all (fun r => r.sets.any (· == "drc"))
#guard uniqueInrOracleRulings.all (fun r => r.sets.any (· == "inr"))
#guard uniqueJ25OracleRulings.all (fun r => r.sets.any (· == "j25"))
#guard uniqueFdnOracleRulings.all (fun r => r.sets.any (· == "fdn"))
#guard uniqueFdcOracleRulings.all (fun r => r.sets.any (· == "fdc"))
#guard uniqueMb2OracleRulings.all (fun r => r.sets.any (· == "mb2"))
#guard uniqueEb2OracleRulings.all (fun r => r.sets.any (· == "eb2"))
#guard uniqueDskOracleRulings.all (fun r => r.sets.any (· == "dsk"))
#guard uniqueDscOracleRulings.all (fun r => r.sets.any (· == "dsc"))
#guard uniqueBlbOracleRulings.all (fun r => r.sets.any (· == "blb"))
#guard uniqueBlcOracleRulings.all (fun r => r.sets.any (· == "blc"))
#guard uniqueAcrOracleRulings.all (fun r => r.sets.any (· == "acr"))
#guard uniqueM3cOracleRulings.all (fun r => r.sets.any (· == "m3c"))
#guard uniqueMh3OracleRulings.all (fun r => r.sets.any (· == "mh3"))
#guard uniqueOtjOracleRulings.all (fun r => r.sets.any (· == "otj"))
#guard uniqueOtpOracleRulings.all (fun r => r.sets.any (· == "otp"))
#guard uniqueOtcOracleRulings.all (fun r => r.sets.any (· == "otc"))
#guard uniqueBigOracleRulings.all (fun r => r.sets.any (· == "big"))
#guard uniquePipOracleRulings.all (fun r => r.sets.any (· == "pip"))
#guard uniqueMkmOracleRulings.all (fun r => r.sets.any (· == "mkm"))
#guard uniqueCluOracleRulings.all (fun r => r.sets.any (· == "clu"))
#guard uniqueMkcOracleRulings.all (fun r => r.sets.any (· == "mkc"))
#guard uniqueRvrOracleRulings.all (fun r => r.sets.any (· == "rvr"))
#guard uniqueLccOracleRulings.all (fun r => r.sets.any (· == "lcc"))
#guard uniqueLciOracleRulings.all (fun r => r.sets.any (· == "lci"))
#guard uniqueRexOracleRulings.all (fun r => r.sets.any (· == "rex"))
#guard uniqueLtrOracleRulings.all (fun r => r.sets.any (· == "ltr"))
#guard uniqueLtcOracleRulings.all (fun r => r.sets.any (· == "ltc"))
#guard uniqueWhoOracleRulings.all (fun r => r.sets.any (· == "who"))
#guard uniqueWoeOracleRulings.all (fun r => r.sets.any (· == "woe"))
#guard uniqueWocOracleRulings.all (fun r => r.sets.any (· == "woc"))
#guard uniqueWotOracleRulings.all (fun r => r.sets.any (· == "wot"))
#guard uniqueCmmOracleRulings.all (fun r => r.sets.any (· == "cmm"))
#guard uniqueMatOracleRulings.all (fun r => r.sets.any (· == "mat"))
#guard uniqueMocOracleRulings.all (fun r => r.sets.any (· == "moc"))
#guard uniqueMulOracleRulings.all (fun r => r.sets.any (· == "mul"))
#guard uniqueMomOracleRulings.all (fun r => r.sets.any (· == "mom"))
#guard uniqueSisOracleRulings.all (fun r => r.sets.any (· == "sis"))
#guard uniqueSirOracleRulings.all (fun r => r.sets.any (· == "sir"))
#guard uniqueOneOracleRulings.all (fun r => r.sets.any (· == "one"))
#guard uniqueOncOracleRulings.all (fun r => r.sets.any (· == "onc"))
#guard uniqueDmrOracleRulings.all (fun r => r.sets.any (· == "dmr"))
#guard uniqueJ22OracleRulings.all (fun r => r.sets.any (· == "j22"))
#guard uniqueBroOracleRulings.all (fun r => r.sets.any (· == "bro"))
#guard uniqueBrrOracleRulings.all (fun r => r.sets.any (· == "brr"))
#guard uniqueBrcOracleRulings.all (fun r => r.sets.any (· == "brc"))
#guard uniqueBotOracleRulings.all (fun r => r.sets.any (· == "bot"))

/-! ### Pairwise set-overlap invariants (single-pass `HashMap` check) -/

private def normSetGroup (s : String) : String :=
  if s == "hob" || s == "hoc" then "hobhoc" else s

private def normSetPair (a b : String) : String × String :=
  if a ≤ b then (a, b) else (b, a)

private def setPairOverlapCounts : Std.HashMap (String × String) Nat :=
  uniqueOracleRulings.foldl
    (init := (Std.HashMap.emptyWithCapacity 700 : Std.HashMap (String × String) Nat))
    fun acc r =>
      let tags : Array String := r.sets.foldl (init := #[]) fun ts s =>
        let ns := normSetGroup s
        if ts.contains ns then ts else ts.push ns
      Id.run do
        let mut m := acc
        for h1 : i in [0:tags.size] do
          for h2 : j in [i + 1:tags.size] do
            let key := normSetPair (tags[i]'h1.upper) (tags[j]'h2.upper)
            m := m.insert key (m.getD key 0 + 1)
        return m

private def expectedSetPairOverlapsChunk1 : Array (String × String × Nat) := #[
  ("hobhoc", "msh", 7), ("hobhoc", "fra", 6), ("msh", "fra", 7), ("hobhoc", "trk", 19), ("msh", "trk", 14),
  ("fra", "trk", 2), ("frc", "trk", 2), ("hobhoc", "trc", 32), ("msh", "trc", 10), ("fra", "trc", 10),
  ("frc", "trc", 40), ("trk", "trc", 47), ("hobhoc", "sds", 9), ("msh", "sds", 3), ("fra", "sds", 1),
  ("frc", "sds", 3), ("trk", "sds", 7), ("trc", "sds", 12), ("hobhoc", "mbc", 12), ("msh", "mbc", 4),
  ("fra", "mbc", 4), ("frc", "mbc", 25), ("trk", "mbc", 5), ("trc", "mbc", 32), ("sds", "mbc", 2),
  ("msh", "mba", 5), ("trk", "mba", 4), ("hobhoc", "spg", 20), ("msh", "spg", 10), ("fra", "spg", 3),
  ("frc", "spg", 4), ("trk", "spg", 11), ("trc", "spg", 53), ("sds", "spg", 7), ("mbc", "spg", 6),
  ("mba", "spg", 0), ("hobhoc", "slz", 11), ("msh", "slz", 5), ("fra", "slz", 7), ("frc", "slz", 10),
  ("trk", "slz", 4), ("trc", "slz", 35), ("sds", "slz", 7), ("mbc", "slz", 4), ("mba", "slz", 0),
  ("spg", "slz", 32), ("hobhoc", "prm", 9), ("msh", "prm", 45), ("fra", "prm", 6), ("frc", "prm", 5),
  ("trk", "prm", 1), ("trc", "prm", 7), ("sds", "prm", 1), ("mbc", "prm", 1), ("mba", "prm", 0),
  ("spg", "prm", 3), ("slz", "prm", 2), ("hobhoc", "msc", 27), ("msh", "msc", 30), ("fra", "msc", 21),
  ("frc", "msc", 61), ("trk", "msc", 18), ("trc", "msc", 135), ("sds", "msc", 8), ("mbc", "msc", 44),
  ("mba", "msc", 4), ("spg", "msc", 46), ("slz", "msc", 31), ("prm", "msc", 18), ("hobhoc", "mar", 18),
  ("msh", "mar", 5), ("fra", "mar", 15), ("frc", "mar", 16), ("trk", "mar", 9), ("trc", "mar", 28),
  ("sds", "mar", 4), ("mbc", "mar", 7), ("mba", "mar", 0), ("spg", "mar", 17), ("slz", "mar", 13),
  ("prm", "mar", 8), ("msc", "mar", 36), ("hobhoc", "sos", 13), ("msh", "sos", 5), ("fra", "sos", 26),
  ("frc", "sos", 8), ("trk", "sos", 6), ("trc", "sos", 21), ("sds", "sos", 1), ("mbc", "sos", 6),
  ("mba", "sos", 3), ("spg", "sos", 10), ("slz", "sos", 3), ("prm", "sos", 6), ("msc", "sos", 32),
  ("mar", "sos", 15), ("hobhoc", "soc", 49), ("msh", "soc", 8), ("fra", "soc", 31), ("frc", "soc", 56),
  ("trk", "soc", 17), ("trc", "soc", 123), ("sds", "soc", 10), ("mbc", "soc", 47), ("mba", "soc", 0),
  ("spg", "soc", 77), ("slz", "soc", 45), ("prm", "soc", 9), ("msc", "soc", 124), ("mar", "soc", 49),
  ("sos", "soc", 41), ("hobhoc", "soa", 13), ("msh", "soa", 0), ("fra", "soa", 15), ("frc", "soa", 5),
  ("trk", "soa", 4), ("trc", "soa", 37), ("sds", "soa", 0), ("mbc", "soa", 1), ("mba", "soa", 0),
  ("spg", "soa", 39), ("slz", "soa", 25), ("prm", "soa", 6), ("msc", "soa", 31), ("mar", "soa", 44),
  ("sos", "soa", 14), ("soc", "soa", 37), ("hobhoc", "tmt", 12), ("msh", "tmt", 12), ("fra", "tmt", 3),
  ("frc", "tmt", 1), ("trk", "tmt", 11), ("trc", "tmt", 9), ("sds", "tmt", 0), ("mbc", "tmt", 4),
  ("mba", "tmt", 5), ("spg", "tmt", 7), ("slz", "tmt", 1), ("prm", "tmt", 9), ("msc", "tmt", 6),
  ("mar", "tmt", 6), ("sos", "tmt", 2), ("soc", "tmt", 10), ("soa", "tmt", 5), ("hobhoc", "tmc", 7),
  ("msh", "tmc", 0), ("fra", "tmc", 0), ("frc", "tmc", 24), ("trk", "tmc", 3), ("trc", "tmc", 41),
  ("sds", "tmc", 0), ("mbc", "tmc", 19), ("mba", "tmc", 0), ("spg", "tmc", 5), ("slz", "tmc", 9),
  ("prm", "tmc", 5), ("msc", "tmc", 43), ("mar", "tmc", 1), ("sos", "tmc", 0), ("soc", "tmc", 40),
  ("soa", "tmc", 0), ("tmt", "tmc", 13), ("hobhoc", "pza", 1), ("msh", "pza", 1), ("fra", "pza", 0),
  ("frc", "pza", 3), ("trk", "pza", 1), ("trc", "pza", 4), ("sds", "pza", 0), ("mbc", "pza", 1),
  ("mba", "pza", 0), ("spg", "pza", 12), ("slz", "pza", 3), ("prm", "pza", 0), ("msc", "pza", 6),
  ("mar", "pza", 3), ("sos", "pza", 0), ("soc", "pza", 10), ("soa", "pza", 0), ("tmt", "pza", 2),
  ("tmc", "pza", 0), ("hobhoc", "ecl", 13), ("msh", "ecl", 8), ("fra", "ecl", 14), ("frc", "ecl", 4),
  ("trk", "ecl", 19), ("trc", "ecl", 15), ("sds", "ecl", 4), ("mbc", "ecl", 7), ("mba", "ecl", 0),
  ("spg", "ecl", 17), ("slz", "ecl", 8), ("prm", "ecl", 5), ("msc", "ecl", 25), ("mar", "ecl", 14),
  ("sos", "ecl", 11), ("soc", "ecl", 27), ("soa", "ecl", 12), ("tmt", "ecl", 3), ("tmc", "ecl", 4),
  ("pza", "ecl", 1), ("hobhoc", "ecc", 18), ("msh", "ecc", 7), ("fra", "ecc", 6), ("frc", "ecc", 31),
  ("trk", "ecc", 6), ("trc", "ecc", 56), ("sds", "ecc", 3), ("mbc", "ecc", 35), ("mba", "ecc", 0),
  ("spg", "ecc", 27), ("slz", "ecc", 19), ("prm", "ecc", 1), ("msc", "ecc", 61), ("mar", "ecc", 2),
  ("sos", "ecc", 12), ("soc", "ecc", 85), ("soa", "ecc", 6), ("tmt", "ecc", 1), ("tmc", "ecc", 31),
  ("pza", "ecc", 2), ("ecl", "ecc", 27), ("hobhoc", "tla", 15), ("msh", "tla", 10), ("fra", "tla", 13),
  ("frc", "tla", 7), ("trk", "tla", 10), ("trc", "tla", 14), ("sds", "tla", 0), ("mbc", "tla", 5),
  ("mba", "tla", 1), ("spg", "tla", 6), ("slz", "tla", 1), ("prm", "tla", 25), ("msc", "tla", 13),
  ("mar", "tla", 14), ("sos", "tla", 13), ("soc", "tla", 23), ("soa", "tla", 9), ("tmt", "tla", 9),
  ("tmc", "tla", 3), ("pza", "tla", 1), ("ecl", "tla", 10), ("ecc", "tla", 5), ("hobhoc", "tle", 25),
  ("msh", "tle", 3), ("fra", "tle", 10), ("frc", "tle", 23), ("trk", "tle", 5), ("trc", "tle", 28),
  ("sds", "tle", 4), ("mbc", "tle", 4), ("mba", "tle", 0), ("spg", "tle", 16), ("slz", "tle", 28),
  ("prm", "tle", 17), ("msc", "tle", 40), ("mar", "tle", 44), ("sos", "tle", 17), ("soc", "tle", 48),
  ("soa", "tle", 14), ("tmt", "tle", 4), ("tmc", "tle", 14), ("pza", "tle", 2), ("ecl", "tle", 5),
  ("ecc", "tle", 16), ("tla", "tle", 38), ("hobhoc", "spm", 2), ("msh", "spm", 17), ("prm", "spm", 22),
  ("msc", "spm", 25), ("mar", "spm", 6), ("soc", "spm", 9), ("ecl", "spm", 6), ("msc", "spe", 5),
  ("ecl", "spe", 1), ("hobhoc", "om1", 1), ("msh", "om1", 14), ("prm", "om1", 18), ("msc", "om1", 20),
  ("mar", "om1", 5), ("soc", "om1", 7), ("ecl", "om1", 4), ("spm", "om1", 76), ("hobhoc", "omb", 8),
  ("frc", "omb", 3), ("trk", "omb", 4), ("trc", "omb", 17), ("sds", "omb", 1), ("spg", "omb", 9),
  ("slz", "omb", 6), ("msc", "omb", 8), ("mar", "omb", 118), ("sos", "omb", 5), ("soc", "omb", 20),
  ("soa", "omb", 10), ("tmt", "omb", 4), ("tmc", "omb", 1), ("pza", "omb", 2), ("ecl", "omb", 1),
  ("ecc", "omb", 2), ("tla", "omb", 4), ("tle", "omb", 6), ("spm", "omb", 5), ("om1", "omb", 5),
  ("hobhoc", "eoe", 14), ("msh", "eoe", 10), ("fra", "eoe", 5), ("frc", "eoe", 2), ("trk", "eoe", 29),
  ("trc", "eoe", 25), ("sds", "eoe", 3), ("mbc", "eoe", 4), ("spg", "eoe", 8), ("slz", "eoe", 3),
  ("prm", "eoe", 2), ("msc", "eoe", 6), ("mar", "eoe", 6), ("sos", "eoe", 8), ("soc", "eoe", 10),
  ("soa", "eoe", 6), ("tmt", "eoe", 10), ("tmc", "eoe", 1), ("ecl", "eoe", 13), ("ecc", "eoe", 6),
  ("tla", "eoe", 15), ("tle", "eoe", 2), ("omb", "eoe", 3), ("hobhoc", "eoc", 17), ("msh", "eoc", 3),
  ("fra", "eoc", 7), ("frc", "eoc", 22), ("trk", "eoc", 18), ("trc", "eoc", 80), ("sds", "eoc", 9),
  ("mbc", "eoc", 17), ("spg", "eoc", 28), ("slz", "eoc", 30), ("prm", "eoc", 1), ("msc", "eoc", 49),
  ("mar", "eoc", 21), ("sos", "eoc", 3), ("soc", "eoc", 69), ("soa", "eoc", 13), ("tmt", "eoc", 8),
  ("tmc", "eoc", 22), ("pza", "eoc", 3), ("ecl", "eoc", 6), ("ecc", "eoc", 53), ("tla", "eoc", 4),
  ("tle", "eoc", 11), ("omb", "eoc", 12), ("eoe", "eoc", 21), ("msh", "eos", 1), ("fra", "eos", 2),
  ("frc", "eos", 5), ("trk", "eos", 2), ("trc", "eos", 4), ("mbc", "eos", 1), ("spg", "eos", 3),
  ("slz", "eos", 2), ("prm", "eos", 1), ("msc", "eos", 4), ("mar", "eos", 2), ("sos", "eos", 2),
  ("soc", "eos", 4), ("tmc", "eos", 1), ("ecl", "eos", 1), ("ecc", "eos", 9), ("tla", "eos", 1),
  ("tle", "eos", 1), ("spm", "eos", 1), ("om1", "eos", 1), ("omb", "eos", 1), ("eoe", "eos", 2),
  ("hobhoc", "fin", 23), ("msh", "fin", 23), ("fra", "fin", 9), ("frc", "fin", 7), ("trk", "fin", 22),
  ("trc", "fin", 24), ("sds", "fin", 9), ("mbc", "fin", 5), ("mba", "fin", 4), ("spg", "fin", 24),
  ("slz", "fin", 7), ("prm", "fin", 15), ("msc", "fin", 22), ("mar", "fin", 17), ("sos", "fin", 12),
  ("soc", "fin", 40), ("soa", "fin", 13), ("tmt", "fin", 12), ("tmc", "fin", 9), ("pza", "fin", 1),
  ("ecl", "fin", 25), ("ecc", "fin", 10), ("tla", "fin", 16), ("tle", "fin", 7), ("spm", "fin", 7),
  ("om1", "fin", 5), ("omb", "fin", 7), ("eoe", "fin", 8), ("eoc", "fin", 18), ("eos", "fin", 1),
  ("hobhoc", "fic", 31), ("msh", "fic", 25), ("fra", "fic", 22), ("frc", "fic", 41), ("trk", "fic", 29),
  ("trc", "fic", 130), ("sds", "fic", 7), ("mbc", "fic", 32), ("mba", "fic", 6), ("spg", "fic", 78),
  ("slz", "fic", 33), ("prm", "fic", 8), ("msc", "fic", 183), ("mar", "fic", 46), ("sos", "fic", 19),
  ("soc", "fic", 142), ("soa", "fic", 30), ("tmt", "fic", 14), ("tmc", "fic", 49), ("pza", "fic", 6),
  ("ecl", "fic", 23), ("ecc", "fic", 62), ("tla", "fic", 15), ("tle", "fic", 24), ("spm", "fic", 10),
  ("spe", "fic", 0), ("om1", "fic", 8), ("omb", "fic", 21), ("eoe", "fic", 13), ("eoc", "fic", 60),
  ("eos", "fic", 13), ("fin", "fic", 74), ("hobhoc", "fca", 4), ("msh", "fca", 4), ("fra", "fca", 7),
  ("frc", "fca", 7), ("trk", "fca", 1), ("trc", "fca", 16), ("sds", "fca", 17), ("mbc", "fca", 4),
  ("mba", "fca", 0), ("spg", "fca", 31), ("slz", "fca", 19), ("prm", "fca", 0), ("msc", "fca", 14),
  ("mar", "fca", 9), ("sos", "fca", 4), ("soc", "fca", 22), ("soa", "fca", 14), ("tmt", "fca", 2),
  ("tmc", "fca", 5), ("pza", "fca", 1), ("ecl", "fca", 3), ("ecc", "fca", 18), ("tla", "fca", 2),
  ("tle", "fca", 12), ("spm", "fca", 2), ("spe", "fca", 0), ("om1", "fca", 2), ("omb", "fca", 6),
  ("eoe", "fca", 1), ("eoc", "fca", 11), ("eos", "fca", 1), ("fin", "fca", 7), ("fic", "fca", 22),
  ("hobhoc", "tdm", 10), ("msh", "tdm", 13), ("fra", "tdm", 4), ("frc", "tdm", 1), ("trk", "tdm", 12),
  ("trc", "tdm", 14), ("sds", "tdm", 4), ("mbc", "tdm", 8), ("mba", "tdm", 3), ("spg", "tdm", 10),
  ("slz", "tdm", 13), ("prm", "tdm", 0), ("msc", "tdm", 20), ("mar", "tdm", 6), ("sos", "tdm", 7),
  ("soc", "tdm", 20), ("soa", "tdm", 11), ("tmt", "tdm", 7), ("tmc", "tdm", 1), ("pza", "tdm", 1),
  ("ecl", "tdm", 22), ("ecc", "tdm", 4), ("tla", "tdm", 5), ("tle", "tdm", 5), ("spm", "tdm", 5),
  ("spe", "tdm", 0), ("om1", "tdm", 3), ("omb", "tdm", 1), ("eoe", "tdm", 6), ("eoc", "tdm", 2)
]

private def expectedSetPairOverlapsChunk2 : Array (String × String × Nat) := #[
  ("eos", "tdm", 1), ("fin", "tdm", 17), ("fic", "tdm", 10), ("fca", "tdm", 3), ("hobhoc", "tdc", 20),
  ("msh", "tdc", 11), ("fra", "tdc", 19), ("frc", "tdc", 41), ("trk", "tdc", 9), ("trc", "tdc", 115),
  ("sds", "tdc", 7), ("mbc", "tdc", 41), ("mba", "tdc", 3), ("spg", "tdc", 85), ("slz", "tdc", 42),
  ("prm", "tdc", 8), ("msc", "tdc", 115), ("mar", "tdc", 58), ("sos", "tdc", 22), ("soc", "tdc", 187),
  ("soa", "tdc", 46), ("tmt", "tdc", 9), ("tmc", "tdc", 32), ("pza", "tdc", 10), ("ecl", "tdc", 25),
  ("ecc", "tdc", 74), ("tla", "tdc", 15), ("tle", "tdc", 42), ("spm", "tdc", 8), ("spe", "tdc", 0),
  ("om1", "tdc", 8), ("omb", "tdc", 18), ("eoe", "tdc", 13), ("eoc", "tdc", 56), ("eos", "tdc", 3),
  ("fin", "tdc", 23), ("fic", "tdc", 124), ("fca", "tdc", 32), ("tdm", "tdc", 35), ("hobhoc", "dft", 2),
  ("msh", "dft", 6), ("fra", "dft", 0), ("frc", "dft", 2), ("trk", "dft", 6), ("trc", "dft", 3),
  ("sds", "dft", 3), ("mbc", "dft", 11), ("mba", "dft", 4), ("spg", "dft", 3), ("slz", "dft", 3),
  ("prm", "dft", 0), ("msc", "dft", 7), ("mar", "dft", 0), ("sos", "dft", 0), ("soc", "dft", 4),
  ("soa", "dft", 0), ("tmt", "dft", 4), ("tmc", "dft", 0), ("pza", "dft", 0), ("ecl", "dft", 2),
  ("ecc", "dft", 3), ("tla", "dft", 3), ("tle", "dft", 1), ("spm", "dft", 0), ("spe", "dft", 0),
  ("om1", "dft", 0), ("omb", "dft", 0), ("eoe", "dft", 3), ("eoc", "dft", 3), ("eos", "dft", 0),
  ("fin", "dft", 7), ("fic", "dft", 7), ("fca", "dft", 0), ("tdm", "dft", 5), ("tdc", "dft", 5),
  ("hobhoc", "drc", 18), ("msh", "drc", 3), ("fra", "drc", 0), ("frc", "drc", 37), ("trk", "drc", 5),
  ("trc", "drc", 60), ("sds", "drc", 8), ("mbc", "drc", 24), ("mba", "drc", 0), ("spg", "drc", 33),
  ("slz", "drc", 15), ("prm", "drc", 1), ("msc", "drc", 54), ("mar", "drc", 9), ("sos", "drc", 1),
  ("soc", "drc", 72), ("soa", "drc", 5), ("tmt", "drc", 3), ("tmc", "drc", 28), ("pza", "drc", 1),
  ("ecl", "drc", 9), ("ecc", "drc", 58), ("tla", "drc", 5), ("tle", "drc", 10), ("spm", "drc", 1),
  ("spe", "drc", 0), ("om1", "drc", 0), ("omb", "drc", 0), ("eoe", "drc", 4), ("eoc", "drc", 37),
  ("eos", "drc", 2), ("fin", "drc", 19), ("fic", "drc", 67), ("fca", "drc", 18), ("tdm", "drc", 3),
  ("tdc", "drc", 61), ("dft", "drc", 7), ("hobhoc", "inr", 18), ("msh", "inr", 8), ("fra", "inr", 12),
  ("frc", "inr", 7), ("trk", "inr", 3), ("trc", "inr", 22), ("sds", "inr", 6), ("mbc", "inr", 5),
  ("mba", "inr", 2), ("spg", "inr", 10), ("slz", "inr", 14), ("prm", "inr", 6), ("msc", "inr", 29),
  ("mar", "inr", 13), ("sos", "inr", 13), ("soc", "inr", 41), ("soa", "inr", 11), ("tmt", "inr", 4),
  ("tmc", "inr", 1), ("pza", "inr", 5), ("ecl", "inr", 12), ("ecc", "inr", 7), ("tla", "inr", 22),
  ("tle", "inr", 25), ("spm", "inr", 2), ("spe", "inr", 0), ("om1", "inr", 1), ("omb", "inr", 2),
  ("eoe", "inr", 11), ("eoc", "inr", 12), ("eos", "inr", 1), ("fin", "inr", 14), ("fic", "inr", 41),
  ("fca", "inr", 3), ("tdm", "inr", 8), ("tdc", "inr", 27), ("dft", "inr", 3), ("drc", "inr", 15),
  ("hobhoc", "j25", 43), ("msh", "j25", 9), ("fra", "j25", 18), ("frc", "j25", 9), ("trk", "j25", 17),
  ("trc", "j25", 58), ("sds", "j25", 12), ("mbc", "j25", 8), ("mba", "j25", 0), ("spg", "j25", 34),
  ("slz", "j25", 19), ("prm", "j25", 12), ("msc", "j25", 48), ("mar", "j25", 28), ("sos", "j25", 18),
  ("soc", "j25", 76), ("soa", "j25", 25), ("tmt", "j25", 12), ("tmc", "j25", 10), ("pza", "j25", 1),
  ("ecl", "j25", 22), ("ecc", "j25", 17), ("tla", "j25", 23), ("tle", "j25", 45), ("spm", "j25", 9),
  ("spe", "j25", 0), ("om1", "j25", 7), ("omb", "j25", 12), ("eoe", "j25", 18), ("eoc", "j25", 22),
  ("eos", "j25", 3), ("fin", "j25", 25), ("fic", "j25", 60), ("fca", "j25", 23), ("tdm", "j25", 12),
  ("tdc", "j25", 71), ("dft", "j25", 7), ("drc", "j25", 17), ("inr", "j25", 60), ("hobhoc", "fdn", 31),
  ("msh", "fdn", 14), ("fra", "fdn", 14), ("frc", "fdn", 9), ("trk", "fdn", 10), ("trc", "fdn", 28),
  ("sds", "fdn", 8), ("mbc", "fdn", 6), ("mba", "fdn", 1), ("spg", "fdn", 30), ("slz", "fdn", 18),
  ("prm", "fdn", 11), ("msc", "fdn", 21), ("mar", "fdn", 25), ("sos", "fdn", 12), ("soc", "fdn", 53),
  ("soa", "fdn", 18), ("tmt", "fdn", 11), ("tmc", "fdn", 6), ("pza", "fdn", 6), ("ecl", "fdn", 22),
  ("ecc", "fdn", 19), ("tla", "fdn", 20), ("tle", "fdn", 31), ("spm", "fdn", 7), ("spe", "fdn", 0),
  ("om1", "fdn", 5), ("omb", "fdn", 16), ("eoe", "fdn", 13), ("eoc", "fdn", 12), ("eos", "fdn", 4),
  ("fin", "fdn", 33), ("fic", "fdn", 37), ("fca", "fdn", 26), ("tdm", "fdn", 13), ("tdc", "fdn", 58),
  ("dft", "fdn", 3), ("drc", "fdn", 24), ("inr", "fdn", 31), ("j25", "fdn", 105), ("hobhoc", "fdc", 28),
  ("msh", "fdc", 5), ("fra", "fdc", 13), ("frc", "fdc", 25), ("trk", "fdc", 8), ("trc", "fdc", 64),
  ("sds", "fdc", 12), ("mbc", "fdc", 17), ("mba", "fdc", 3), ("spg", "fdc", 53), ("slz", "fdc", 26),
  ("prm", "fdc", 7), ("msc", "fdc", 72), ("mar", "fdc", 23), ("sos", "fdc", 10), ("soc", "fdc", 75),
  ("soa", "fdc", 20), ("tmt", "fdc", 7), ("tmc", "fdc", 9), ("pza", "fdc", 6), ("ecl", "fdc", 16),
  ("ecc", "fdc", 52), ("tla", "fdc", 11), ("tle", "fdc", 22), ("spm", "fdc", 1), ("spe", "fdc", 0),
  ("om1", "fdc", 1), ("omb", "fdc", 11), ("eoe", "fdc", 8), ("eoc", "fdc", 59), ("eos", "fdc", 5),
  ("fin", "fdc", 19), ("fic", "fdc", 79), ("fca", "fdc", 24), ("tdm", "fdc", 11), ("tdc", "fdc", 96),
  ("dft", "fdc", 4), ("drc", "fdc", 69), ("inr", "fdc", 26), ("j25", "fdc", 79), ("fdn", "fdc", 111),
  ("hobhoc", "mb2", 21), ("msh", "mb2", 5), ("fra", "mb2", 14), ("frc", "mb2", 22), ("trk", "mb2", 5),
  ("trc", "mb2", 43), ("sds", "mb2", 6), ("mbc", "mb2", 4), ("mba", "mb2", 7), ("spg", "mb2", 79),
  ("slz", "mb2", 61), ("prm", "mb2", 7), ("msc", "mb2", 55), ("mar", "mb2", 38), ("sos", "mb2", 20),
  ("soc", "mb2", 77), ("soa", "mb2", 48), ("tmt", "mb2", 4), ("tmc", "mb2", 8), ("pza", "mb2", 14),
  ("ecl", "mb2", 13), ("ecc", "mb2", 36), ("tla", "mb2", 14), ("tle", "mb2", 30), ("spm", "mb2", 3),
  ("spe", "mb2", 0), ("om1", "mb2", 2), ("omb", "mb2", 17), ("eoe", "mb2", 12), ("eoc", "mb2", 18),
  ("eos", "mb2", 11), ("fin", "mb2", 12), ("fic", "mb2", 36), ("fca", "mb2", 30), ("tdm", "mb2", 12),
  ("tdc", "mb2", 67), ("dft", "mb2", 0), ("drc", "mb2", 13), ("inr", "mb2", 27), ("j25", "mb2", 39),
  ("fdn", "mb2", 12), ("fdc", "mb2", 26), ("hobhoc", "eb2", 0), ("msh", "eb2", 0), ("fra", "eb2", 0),
  ("frc", "eb2", 0), ("trk", "eb2", 0), ("trc", "eb2", 0), ("sds", "eb2", 0), ("mbc", "eb2", 0),
  ("mba", "eb2", 0), ("spg", "eb2", 0), ("slz", "eb2", 0), ("prm", "eb2", 0), ("msc", "eb2", 0),
  ("mar", "eb2", 0), ("sos", "eb2", 0), ("soc", "eb2", 0), ("soa", "eb2", 0), ("tmt", "eb2", 0),
  ("tmc", "eb2", 0), ("pza", "eb2", 0), ("ecl", "eb2", 0), ("ecc", "eb2", 0), ("tla", "eb2", 0),
  ("tle", "eb2", 0), ("spm", "eb2", 0), ("spe", "eb2", 0), ("om1", "eb2", 0), ("omb", "eb2", 0),
  ("eoe", "eb2", 0), ("eoc", "eb2", 0), ("eos", "eb2", 0), ("fin", "eb2", 0), ("fic", "eb2", 0),
  ("fca", "eb2", 0), ("tdm", "eb2", 0), ("tdc", "eb2", 0), ("dft", "eb2", 0), ("drc", "eb2", 0),
  ("inr", "eb2", 0), ("j25", "eb2", 0), ("fdn", "eb2", 0), ("fdc", "eb2", 0), ("mb2", "eb2", 0),
  ("hobhoc", "dsk", 3), ("msh", "dsk", 8), ("fra", "dsk", 2), ("frc", "dsk", 4), ("trk", "dsk", 8),
  ("trc", "dsk", 6), ("sds", "dsk", 1), ("mbc", "dsk", 7), ("mba", "dsk", 4), ("spg", "dsk", 6),
  ("slz", "dsk", 5), ("prm", "dsk", 1), ("msc", "dsk", 9), ("mar", "dsk", 2), ("sos", "dsk", 1),
  ("soc", "dsk", 17), ("soa", "dsk", 0), ("tmt", "dsk", 7), ("tmc", "dsk", 1), ("pza", "dsk", 1),
  ("ecl", "dsk", 10), ("ecc", "dsk", 3), ("tla", "dsk", 2), ("tle", "dsk", 1), ("spm", "dsk", 5),
  ("spe", "dsk", 1), ("om1", "dsk", 3), ("omb", "dsk", 1), ("eoe", "dsk", 0), ("eoc", "dsk", 0),
  ("eos", "dsk", 2), ("fin", "dsk", 11), ("fic", "dsk", 8), ("fca", "dsk", 1), ("tdm", "dsk", 13),
  ("tdc", "dsk", 9), ("dft", "dsk", 4), ("drc", "dsk", 4), ("inr", "dsk", 4), ("j25", "dsk", 10),
  ("fdn", "dsk", 11), ("fdc", "dsk", 3), ("mb2", "dsk", 6), ("eb2", "dsk", 0), ("hobhoc", "dsc", 26),
  ("msh", "dsc", 11), ("fra", "dsc", 12), ("frc", "dsc", 40), ("trk", "dsc", 14), ("trc", "dsc", 107),
  ("sds", "dsc", 22), ("mbc", "dsc", 30), ("mba", "dsc", 3), ("spg", "dsc", 76), ("slz", "dsc", 48),
  ("prm", "dsc", 8), ("msc", "dsc", 107), ("mar", "dsc", 41), ("sos", "dsc", 23), ("soc", "dsc", 141),
  ("soa", "dsc", 33), ("tmt", "dsc", 12), ("tmc", "dsc", 29), ("pza", "dsc", 13), ("ecl", "dsc", 16),
  ("ecc", "dsc", 51), ("tla", "dsc", 16), ("tle", "dsc", 39), ("spm", "dsc", 4), ("spe", "dsc", 0),
  ("om1", "dsc", 3), ("omb", "dsc", 19), ("eoe", "dsc", 9), ("eoc", "dsc", 76), ("eos", "dsc", 1),
  ("fin", "dsc", 47), ("fic", "dsc", 119), ("fca", "dsc", 44), ("tdm", "dsc", 18), ("tdc", "dsc", 150),
  ("dft", "dsc", 8), ("drc", "dsc", 79), ("inr", "dsc", 32), ("j25", "dsc", 55), ("fdn", "dsc", 33),
  ("fdc", "dsc", 63), ("mb2", "dsc", 60), ("eb2", "dsc", 0), ("dsk", "dsc", 30), ("hobhoc", "blb", 22),
  ("msh", "blb", 14), ("fra", "blb", 6), ("frc", "blb", 3), ("trk", "blb", 13), ("trc", "blb", 14),
  ("sds", "blb", 3), ("mbc", "blb", 9), ("mba", "blb", 5), ("spg", "blb", 8), ("slz", "blb", 7),
  ("prm", "blb", 2), ("msc", "blb", 15), ("mar", "blb", 9), ("sos", "blb", 13), ("soc", "blb", 26),
  ("soa", "blb", 4), ("tmt", "blb", 11), ("tmc", "blb", 4), ("pza", "blb", 1), ("ecl", "blb", 18),
  ("ecc", "blb", 10), ("tla", "blb", 11), ("tle", "blb", 14), ("spm", "blb", 5), ("spe", "blb", 0),
  ("om1", "blb", 4), ("omb", "blb", 1), ("eoe", "blb", 10), ("eoc", "blb", 5), ("eos", "blb", 2),
  ("fin", "blb", 14), ("fic", "blb", 15), ("fca", "blb", 1), ("tdm", "blb", 22), ("tdc", "blb", 17),
  ("dft", "blb", 7), ("drc", "blb", 7), ("inr", "blb", 8), ("j25", "blb", 18), ("fdn", "blb", 23),
  ("fdc", "blb", 19), ("mb2", "blb", 3), ("eb2", "blb", 0), ("dsk", "blb", 11), ("dsc", "blb", 11),
  ("hobhoc", "blc", 44), ("msh", "blc", 9), ("fra", "blc", 9), ("frc", "blc", 54), ("trk", "blc", 13),
  ("trc", "blc", 86), ("sds", "blc", 10), ("mbc", "blc", 34), ("mba", "blc", 0), ("spg", "blc", 54)
]

private def expectedSetPairOverlapsChunk3 : Array (String × String × Nat) := #[
  ("slz", "blc", 24), ("prm", "blc", 3), ("msc", "blc", 116), ("mar", "blc", 52), ("sos", "blc", 11),
  ("soc", "blc", 156), ("soa", "blc", 16), ("tmt", "blc", 14), ("tmc", "blc", 42), ("pza", "blc", 10),
  ("ecl", "blc", 15), ("ecc", "blc", 85), ("tla", "blc", 9), ("tle", "blc", 62), ("spm", "blc", 2),
  ("spe", "blc", 0), ("om1", "blc", 1), ("omb", "blc", 20), ("eoe", "blc", 13), ("eoc", "blc", 52),
  ("eos", "blc", 3), ("fin", "blc", 32), ("fic", "blc", 138), ("fca", "blc", 21), ("tdm", "blc", 9),
  ("tdc", "blc", 136), ("dft", "blc", 3), ("drc", "blc", 67), ("inr", "blc", 24), ("j25", "blc", 81),
  ("fdn", "blc", 40), ("fdc", "blc", 92), ("mb2", "blc", 59), ("eb2", "blc", 0), ("dsk", "blc", 3),
  ("dsc", "blc", 117), ("blb", "blc", 46), ("hobhoc", "acr", 3), ("msh", "acr", 4), ("fra", "acr", 0),
  ("frc", "acr", 2), ("trk", "acr", 2), ("trc", "acr", 9), ("sds", "acr", 0), ("mbc", "acr", 4),
  ("mba", "acr", 0), ("spg", "acr", 8), ("slz", "acr", 7), ("prm", "acr", 0), ("msc", "acr", 10),
  ("mar", "acr", 8), ("sos", "acr", 0), ("soc", "acr", 17), ("soa", "acr", 0), ("tmt", "acr", 0),
  ("tmc", "acr", 9), ("pza", "acr", 2), ("ecl", "acr", 0), ("ecc", "acr", 10), ("tla", "acr", 3),
  ("tle", "acr", 4), ("spm", "acr", 1), ("spe", "acr", 0), ("om1", "acr", 1), ("omb", "acr", 5),
  ("eoe", "acr", 1), ("eoc", "acr", 0), ("eos", "acr", 0), ("fin", "acr", 2), ("fic", "acr", 26),
  ("fca", "acr", 13), ("tdm", "acr", 0), ("tdc", "acr", 9), ("dft", "acr", 0), ("drc", "acr", 2),
  ("inr", "acr", 0), ("j25", "acr", 2), ("fdn", "acr", 2), ("fdc", "acr", 7), ("mb2", "acr", 10),
  ("eb2", "acr", 0), ("dsk", "acr", 7), ("dsc", "acr", 12), ("blb", "acr", 2), ("blc", "acr", 7),
  ("hobhoc", "m3c", 31), ("msh", "m3c", 3), ("fra", "m3c", 15), ("frc", "m3c", 37), ("trk", "m3c", 14),
  ("trc", "m3c", 94), ("sds", "m3c", 13), ("mbc", "m3c", 28), ("mba", "m3c", 0), ("spg", "m3c", 58),
  ("slz", "m3c", 46), ("prm", "m3c", 8), ("msc", "m3c", 110), ("mar", "m3c", 25), ("sos", "m3c", 19),
  ("soc", "m3c", 147), ("soa", "m3c", 22), ("tmt", "m3c", 5), ("tmc", "m3c", 26), ("pza", "m3c", 7),
  ("ecl", "m3c", 24), ("ecc", "m3c", 83), ("tla", "m3c", 13), ("tle", "m3c", 41), ("spm", "m3c", 2),
  ("spe", "m3c", 0), ("om1", "m3c", 2), ("omb", "m3c", 10), ("eoe", "m3c", 10), ("eoc", "m3c", 70),
  ("eos", "m3c", 18), ("fin", "m3c", 20), ("fic", "m3c", 112), ("fca", "m3c", 38), ("tdm", "m3c", 3),
  ("tdc", "m3c", 119), ("dft", "m3c", 3), ("drc", "m3c", 88), ("inr", "m3c", 46), ("j25", "m3c", 51),
  ("fdn", "m3c", 58), ("fdc", "m3c", 108), ("mb2", "m3c", 72), ("eb2", "m3c", 0), ("dsk", "m3c", 2),
  ("dsc", "m3c", 95), ("blb", "m3c", 12), ("blc", "m3c", 105), ("acr", "m3c", 10), ("hobhoc", "mh3", 37),
  ("msh", "mh3", 23), ("fra", "mh3", 19), ("frc", "mh3", 17), ("trk", "mh3", 14), ("trc", "mh3", 32),
  ("sds", "mh3", 16), ("mbc", "mh3", 21), ("mba", "mh3", 3), ("spg", "mh3", 58), ("slz", "mh3", 28),
  ("prm", "mh3", 12), ("msc", "mh3", 57), ("mar", "mh3", 37), ("sos", "mh3", 22), ("soc", "mh3", 110),
  ("soa", "mh3", 30), ("tmt", "mh3", 14), ("tmc", "mh3", 7), ("pza", "mh3", 7), ("ecl", "mh3", 25),
  ("ecc", "mh3", 39), ("tla", "mh3", 23), ("tle", "mh3", 33), ("spm", "mh3", 10), ("spe", "mh3", 0),
  ("om1", "mh3", 8), ("omb", "mh3", 10), ("eoe", "mh3", 11), ("eoc", "mh3", 24), ("eos", "mh3", 6),
  ("fin", "mh3", 44), ("fic", "mh3", 74), ("fca", "mh3", 20), ("tdm", "mh3", 14), ("tdc", "mh3", 58),
  ("dft", "mh3", 7), ("drc", "mh3", 43), ("inr", "mh3", 36), ("j25", "mh3", 62), ("fdn", "mh3", 26),
  ("fdc", "mh3", 54), ("mb2", "mh3", 50), ("eb2", "mh3", 0), ("dsk", "mh3", 12), ("dsc", "mh3", 62),
  ("blb", "mh3", 21), ("blc", "mh3", 67), ("acr", "mh3", 9), ("m3c", "mh3", 100), ("hobhoc", "otj", 11),
  ("msh", "otj", 7), ("fra", "otj", 10), ("frc", "otj", 8), ("trk", "otj", 9), ("trc", "otj", 13),
  ("sds", "otj", 11), ("mbc", "otj", 10), ("mba", "otj", 1), ("spg", "otj", 8), ("slz", "otj", 4),
  ("prm", "otj", 6), ("msc", "otj", 22), ("mar", "otj", 28), ("sos", "otj", 10), ("soc", "otj", 22),
  ("soa", "otj", 26), ("tmt", "otj", 4), ("tmc", "otj", 2), ("pza", "otj", 1), ("ecl", "otj", 16),
  ("ecc", "otj", 7), ("tla", "otj", 8), ("tle", "otj", 10), ("spm", "otj", 6), ("spe", "otj", 0),
  ("om1", "otj", 5), ("omb", "otj", 1), ("eoe", "otj", 7), ("eoc", "otj", 7), ("eos", "otj", 3),
  ("fin", "otj", 18), ("fic", "otj", 20), ("fca", "otj", 3), ("tdm", "otj", 10), ("tdc", "otj", 18),
  ("dft", "otj", 9), ("drc", "otj", 11), ("inr", "otj", 16), ("j25", "otj", 25), ("fdn", "otj", 24),
  ("fdc", "otj", 14), ("mb2", "otj", 10), ("eb2", "otj", 0), ("dsk", "otj", 7), ("dsc", "otj", 18),
  ("blb", "otj", 8), ("blc", "otj", 6), ("acr", "otj", 3), ("m3c", "otj", 16), ("mh3", "otj", 15),
  ("hobhoc", "otp", 10), ("msh", "otp", 5), ("fra", "otp", 13), ("frc", "otp", 9), ("trk", "otp", 3),
  ("trc", "otp", 20), ("sds", "otp", 0), ("mbc", "otp", 2), ("mba", "otp", 0), ("spg", "otp", 9),
  ("slz", "otp", 23), ("prm", "otp", 7), ("msc", "otp", 17), ("mar", "otp", 31), ("sos", "otp", 10),
  ("soc", "otp", 26), ("soa", "otp", 6), ("tmt", "otp", 3), ("tmc", "otp", 1), ("pza", "otp", 3),
  ("ecl", "otp", 8), ("ecc", "otp", 9), ("tla", "otp", 21), ("tle", "otp", 10), ("spm", "otp", 3),
  ("spe", "otp", 0), ("om1", "otp", 1), ("omb", "otp", 21), ("eoe", "otp", 10), ("eoc", "otp", 13),
  ("eos", "otp", 0), ("fin", "otp", 9), ("fic", "otp", 37), ("fca", "otp", 14), ("tdm", "otp", 4),
  ("tdc", "otp", 15), ("dft", "otp", 0), ("drc", "otp", 4), ("inr", "otp", 39), ("j25", "otp", 26),
  ("fdn", "otp", 16), ("fdc", "otp", 15), ("mb2", "otp", 43), ("eb2", "otp", 0), ("dsk", "otp", 3),
  ("dsc", "otp", 19), ("blb", "otp", 5), ("blc", "otp", 10), ("acr", "otp", 3), ("m3c", "otp", 29),
  ("mh3", "otp", 22), ("otj", "otp", 10), ("hobhoc", "otc", 32), ("msh", "otc", 7), ("fra", "otc", 23),
  ("frc", "otc", 57), ("trk", "otc", 9), ("trc", "otc", 109), ("sds", "otc", 13), ("mbc", "otc", 37),
  ("mba", "otc", 0), ("spg", "otc", 62), ("slz", "otc", 56), ("prm", "otc", 8), ("msc", "otc", 124),
  ("mar", "otc", 45), ("sos", "otc", 24), ("soc", "otc", 182), ("soa", "otc", 46), ("tmt", "otc", 7),
  ("tmc", "otc", 31), ("pza", "otc", 12), ("ecl", "otc", 17), ("ecc", "otc", 72), ("tla", "otc", 18),
  ("tle", "otc", 46), ("spm", "otc", 1), ("spe", "otc", 0), ("om1", "otc", 1), ("omb", "otc", 15),
  ("eoe", "otc", 11), ("eoc", "otc", 78), ("eos", "otc", 7), ("fin", "otc", 24), ("fic", "otc", 124),
  ("fca", "otc", 32), ("tdm", "otc", 15), ("tdc", "otc", 164), ("dft", "otc", 5), ("drc", "otc", 55),
  ("inr", "otc", 27), ("j25", "otc", 82), ("fdn", "otc", 40), ("fdc", "otc", 71), ("mb2", "otc", 80),
  ("eb2", "otc", 0), ("dsk", "otc", 5), ("dsc", "otc", 148), ("blb", "otc", 9), ("blc", "otc", 110),
  ("acr", "otc", 15), ("m3c", "otc", 159), ("mh3", "otc", 74), ("otj", "otc", 28), ("otp", "otc", 30),
  ("hobhoc", "big", 5), ("msh", "big", 3), ("fra", "big", 3), ("frc", "big", 1), ("trk", "big", 2),
  ("trc", "big", 5), ("sds", "big", 2), ("mbc", "big", 1), ("mba", "big", 0), ("spg", "big", 1),
  ("slz", "big", 1), ("prm", "big", 2), ("msc", "big", 5), ("mar", "big", 7), ("sos", "big", 2),
  ("soc", "big", 8), ("soa", "big", 0), ("tmt", "big", 1), ("tmc", "big", 1), ("pza", "big", 0),
  ("ecl", "big", 6), ("ecc", "big", 1), ("tla", "big", 2), ("tle", "big", 3), ("spm", "big", 1),
  ("spe", "big", 0), ("om1", "big", 1), ("omb", "big", 3), ("eoe", "big", 1), ("eoc", "big", 0),
  ("eos", "big", 0), ("fin", "big", 6), ("fic", "big", 4), ("fca", "big", 0), ("tdm", "big", 6),
  ("tdc", "big", 8), ("dft", "big", 0), ("drc", "big", 2), ("inr", "big", 5), ("j25", "big", 11),
  ("fdn", "big", 9), ("fdc", "big", 5), ("mb2", "big", 11), ("eb2", "big", 0), ("dsk", "big", 3),
  ("dsc", "big", 6), ("blb", "big", 6), ("blc", "big", 10), ("acr", "big", 3), ("m3c", "big", 1),
  ("mh3", "big", 8), ("otj", "big", 15), ("otp", "big", 5), ("otc", "big", 10), ("hobhoc", "pip", 23),
  ("msh", "pip", 15), ("fra", "pip", 24), ("frc", "pip", 31), ("trk", "pip", 13), ("trc", "pip", 79),
  ("sds", "pip", 4), ("mbc", "pip", 26), ("mba", "pip", 4), ("spg", "pip", 35), ("slz", "pip", 33),
  ("prm", "pip", 4), ("msc", "pip", 92), ("mar", "pip", 38), ("sos", "pip", 3), ("soc", "pip", 76),
  ("soa", "pip", 26), ("tmt", "pip", 14), ("tmc", "pip", 48), ("pza", "pip", 7), ("ecl", "pip", 16),
  ("ecc", "pip", 52), ("tla", "pip", 10), ("tle", "pip", 23), ("spm", "pip", 5), ("spe", "pip", 0),
  ("om1", "pip", 5), ("omb", "pip", 12), ("eoe", "pip", 14), ("eoc", "pip", 56), ("eos", "pip", 8),
  ("fin", "pip", 21), ("fic", "pip", 139), ("fca", "pip", 15), ("tdm", "pip", 10), ("tdc", "pip", 89),
  ("dft", "pip", 7), ("drc", "pip", 68), ("inr", "pip", 14), ("j25", "pip", 40), ("fdn", "pip", 23),
  ("fdc", "pip", 55), ("mb2", "pip", 31), ("eb2", "pip", 0), ("dsk", "pip", 6), ("dsc", "pip", 73),
  ("blb", "pip", 15), ("blc", "pip", 91), ("acr", "pip", 2), ("m3c", "pip", 80), ("mh3", "pip", 70),
  ("otj", "pip", 9), ("otp", "pip", 15), ("otc", "pip", 78), ("big", "pip", 6), ("hobhoc", "mkm", 11),
  ("msh", "mkm", 2), ("fra", "mkm", 3), ("frc", "mkm", 0), ("trk", "mkm", 6), ("trc", "mkm", 11),
  ("sds", "mkm", 0), ("mbc", "mkm", 8), ("mba", "mkm", 6), ("spg", "mkm", 9), ("slz", "mkm", 0),
  ("prm", "mkm", 5), ("msc", "mkm", 5), ("mar", "mkm", 2), ("sos", "mkm", 0), ("soc", "mkm", 10),
  ("soa", "mkm", 5), ("tmt", "mkm", 8), ("tmc", "mkm", 4), ("pza", "mkm", 1), ("ecl", "mkm", 7),
  ("ecc", "mkm", 12), ("tla", "mkm", 6), ("tle", "mkm", 2), ("spm", "mkm", 6), ("spe", "mkm", 0),
  ("om1", "mkm", 4), ("omb", "mkm", 0), ("eoe", "mkm", 3), ("eoc", "mkm", 7), ("eos", "mkm", 1),
  ("fin", "mkm", 5), ("fic", "mkm", 9), ("fca", "mkm", 1), ("tdm", "mkm", 5), ("tdc", "mkm", 3),
  ("dft", "mkm", 0), ("drc", "mkm", 6), ("inr", "mkm", 7), ("j25", "mkm", 11), ("fdn", "mkm", 5),
  ("fdc", "mkm", 6), ("mb2", "mkm", 5), ("eb2", "mkm", 0), ("dsk", "mkm", 11), ("dsc", "mkm", 9),
  ("blb", "mkm", 5), ("blc", "mkm", 4), ("acr", "mkm", 23), ("m3c", "mkm", 2), ("mh3", "mkm", 17)
]

private def expectedSetPairOverlapsChunk4 : Array (String × String × Nat) := #[
  ("otj", "mkm", 7), ("otp", "mkm", 5), ("otc", "mkm", 4), ("big", "mkm", 4), ("pip", "mkm", 10),
  ("hobhoc", "clu", 11), ("msh", "clu", 4), ("fra", "clu", 18), ("frc", "clu", 10), ("trk", "clu", 9),
  ("trc", "clu", 28), ("sds", "clu", 4), ("mbc", "clu", 7), ("mba", "clu", 0), ("spg", "clu", 12),
  ("slz", "clu", 4), ("prm", "clu", 10), ("msc", "clu", 31), ("mar", "clu", 26), ("sos", "clu", 10),
  ("soc", "clu", 47), ("soa", "clu", 20), ("tmt", "clu", 3), ("tmc", "clu", 10), ("pza", "clu", 1),
  ("ecl", "clu", 18), ("ecc", "clu", 4), ("tla", "clu", 14), ("tle", "clu", 14), ("spm", "clu", 5),
  ("spe", "clu", 0), ("om1", "clu", 3), ("omb", "clu", 1), ("eoe", "clu", 8), ("eoc", "clu", 15),
  ("eos", "clu", 1), ("fin", "clu", 8), ("fic", "clu", 42), ("fca", "clu", 14), ("tdm", "clu", 2),
  ("tdc", "clu", 37), ("dft", "clu", 0), ("drc", "clu", 11), ("inr", "clu", 15), ("j25", "clu", 59),
  ("fdn", "clu", 31), ("fdc", "clu", 33), ("mb2", "clu", 16), ("eb2", "clu", 0), ("dsk", "clu", 2),
  ("dsc", "clu", 41), ("blb", "clu", 9), ("blc", "clu", 25), ("acr", "clu", 5), ("m3c", "clu", 45),
  ("mh3", "clu", 39), ("otj", "clu", 9), ("otp", "clu", 19), ("otc", "clu", 45), ("big", "clu", 5),
  ("pip", "clu", 32), ("mkm", "clu", 18), ("hobhoc", "mkc", 28), ("msh", "mkc", 12), ("fra", "mkc", 15),
  ("frc", "mkc", 44), ("trk", "mkc", 11), ("trc", "mkc", 120), ("sds", "mkc", 5), ("mbc", "mkc", 37),
  ("mba", "mkc", 9), ("spg", "mkc", 74), ("slz", "mkc", 51), ("prm", "mkc", 12), ("msc", "mkc", 110),
  ("mar", "mkc", 44), ("sos", "mkc", 14), ("soc", "mkc", 153), ("soa", "mkc", 51), ("tmt", "mkc", 8),
  ("tmc", "mkc", 28), ("pza", "mkc", 9), ("ecl", "mkc", 15), ("ecc", "mkc", 56), ("tla", "mkc", 15),
  ("tle", "mkc", 34), ("spm", "mkc", 3), ("spe", "mkc", 0), ("om1", "mkc", 3), ("omb", "mkc", 15),
  ("eoe", "mkc", 9), ("eoc", "mkc", 60), ("eos", "mkc", 4), ("fin", "mkc", 22), ("fic", "mkc", 134),
  ("fca", "mkc", 22), ("tdm", "mkc", 11), ("tdc", "mkc", 150), ("dft", "mkc", 7), ("drc", "mkc", 69),
  ("inr", "mkc", 19), ("j25", "mkc", 48), ("fdn", "mkc", 42), ("fdc", "mkc", 85), ("mb2", "mkc", 46),
  ("eb2", "mkc", 0), ("dsk", "mkc", 11), ("dsc", "mkc", 144), ("blb", "mkc", 13), ("blc", "mkc", 125),
  ("acr", "mkc", 22), ("m3c", "mkc", 93), ("mh3", "mkc", 60), ("otj", "mkc", 13), ("otp", "mkc", 28),
  ("otc", "mkc", 137), ("big", "mkc", 8), ("pip", "mkc", 101), ("mkm", "mkc", 41), ("clu", "mkc", 57),
  ("hobhoc", "rvr", 3), ("msh", "rvr", 7), ("fra", "rvr", 17), ("frc", "rvr", 5), ("trk", "rvr", 8),
  ("trc", "rvr", 11), ("sds", "rvr", 3), ("mbc", "rvr", 2), ("mba", "rvr", 0), ("spg", "rvr", 12),
  ("slz", "rvr", 26), ("prm", "rvr", 2), ("msc", "rvr", 34), ("mar", "rvr", 28), ("sos", "rvr", 6),
  ("soc", "rvr", 26), ("soa", "rvr", 12), ("tmt", "rvr", 4), ("tmc", "rvr", 5), ("pza", "rvr", 9),
  ("ecl", "rvr", 17), ("ecc", "rvr", 9), ("tla", "rvr", 7), ("tle", "rvr", 7), ("spm", "rvr", 1),
  ("spe", "rvr", 0), ("om1", "rvr", 1), ("omb", "rvr", 4), ("eoe", "rvr", 9), ("eoc", "rvr", 27),
  ("eos", "rvr", 6), ("fin", "rvr", 7), ("fic", "rvr", 33), ("fca", "rvr", 28), ("tdm", "rvr", 5),
  ("tdc", "rvr", 43), ("dft", "rvr", 0), ("drc", "rvr", 16), ("inr", "rvr", 7), ("j25", "rvr", 39),
  ("fdn", "rvr", 34), ("fdc", "rvr", 20), ("mb2", "rvr", 31), ("eb2", "rvr", 0), ("dsk", "rvr", 3),
  ("dsc", "rvr", 44), ("blb", "rvr", 6), ("blc", "rvr", 26), ("acr", "rvr", 9), ("m3c", "rvr", 33),
  ("mh3", "rvr", 38), ("otj", "rvr", 4), ("otp", "rvr", 23), ("otc", "rvr", 55), ("big", "rvr", 6),
  ("pip", "rvr", 34), ("mkm", "rvr", 4), ("clu", "rvr", 95), ("mkc", "rvr", 37), ("hobhoc", "lcc", 36),
  ("msh", "lcc", 18), ("fra", "lcc", 20), ("frc", "lcc", 35), ("trk", "lcc", 20), ("trc", "lcc", 104),
  ("sds", "lcc", 20), ("mbc", "lcc", 29), ("mba", "lcc", 4), ("spg", "lcc", 69), ("slz", "lcc", 38),
  ("prm", "lcc", 7), ("msc", "lcc", 130), ("mar", "lcc", 41), ("sos", "lcc", 11), ("soc", "lcc", 136),
  ("soa", "lcc", 31), ("tmt", "lcc", 13), ("tmc", "lcc", 33), ("pza", "lcc", 23), ("ecl", "lcc", 22),
  ("ecc", "lcc", 95), ("tla", "lcc", 16), ("tle", "lcc", 46), ("spm", "lcc", 6), ("spe", "lcc", 0),
  ("om1", "lcc", 5), ("omb", "lcc", 16), ("eoe", "lcc", 11), ("eoc", "lcc", 75), ("eos", "lcc", 1),
  ("fin", "lcc", 46), ("fic", "lcc", 175), ("fca", "lcc", 49), ("tdm", "lcc", 9), ("tdc", "lcc", 136),
  ("dft", "lcc", 8), ("drc", "lcc", 65), ("inr", "lcc", 22), ("j25", "lcc", 61), ("fdn", "lcc", 46),
  ("fdc", "lcc", 107), ("mb2", "lcc", 54), ("eb2", "lcc", 0), ("dsk", "lcc", 8), ("dsc", "lcc", 137),
  ("blb", "lcc", 18), ("blc", "lcc", 155), ("acr", "lcc", 10), ("m3c", "lcc", 133), ("mh3", "lcc", 92),
  ("otj", "lcc", 17), ("otp", "lcc", 16), ("otc", "lcc", 147), ("big", "lcc", 6), ("pip", "lcc", 109),
  ("mkm", "lcc", 3), ("clu", "lcc", 51), ("mkc", "lcc", 148), ("rvr", "lcc", 49), ("hobhoc", "lci", 17),
  ("msh", "lci", 7), ("fra", "lci", 6), ("frc", "lci", 8), ("trk", "lci", 13), ("trc", "lci", 18),
  ("sds", "lci", 0), ("mbc", "lci", 6), ("mba", "lci", 4), ("spg", "lci", 14), ("slz", "lci", 2),
  ("prm", "lci", 7), ("msc", "lci", 25), ("mar", "lci", 11), ("sos", "lci", 12), ("soc", "lci", 32),
  ("soa", "lci", 8), ("tmt", "lci", 9), ("tmc", "lci", 4), ("pza", "lci", 1), ("ecl", "lci", 10),
  ("ecc", "lci", 12), ("tla", "lci", 10), ("tle", "lci", 13), ("spm", "lci", 3), ("spe", "lci", 0),
  ("om1", "lci", 1), ("omb", "lci", 2), ("eoe", "lci", 1), ("eoc", "lci", 7), ("eos", "lci", 6),
  ("fin", "lci", 31), ("fic", "lci", 35), ("fca", "lci", 2), ("tdm", "lci", 8), ("tdc", "lci", 8),
  ("dft", "lci", 4), ("drc", "lci", 14), ("inr", "lci", 7), ("j25", "lci", 19), ("fdn", "lci", 24),
  ("fdc", "lci", 18), ("mb2", "lci", 10), ("eb2", "lci", 0), ("dsk", "lci", 7), ("dsc", "lci", 25),
  ("blb", "lci", 10), ("blc", "lci", 28), ("acr", "lci", 2), ("m3c", "lci", 29), ("mh3", "lci", 34),
  ("otj", "lci", 10), ("otp", "lci", 7), ("otc", "lci", 8), ("big", "lci", 1), ("pip", "lci", 7),
  ("mkm", "lci", 6), ("clu", "lci", 7), ("mkc", "lci", 13), ("rvr", "lci", 3), ("lcc", "lci", 53),
  ("hobhoc", "rex", 3), ("msh", "rex", 0), ("fra", "rex", 0), ("frc", "rex", 3), ("trk", "rex", 0),
  ("trc", "rex", 9), ("sds", "rex", 0), ("mbc", "rex", 4), ("mba", "rex", 0), ("spg", "rex", 13),
  ("slz", "rex", 3), ("prm", "rex", 0), ("msc", "rex", 14), ("mar", "rex", 10), ("sos", "rex", 2),
  ("soc", "rex", 19), ("soa", "rex", 0), ("tmt", "rex", 0), ("tmc", "rex", 9), ("pza", "rex", 10),
  ("ecl", "rex", 0), ("ecc", "rex", 10), ("tla", "rex", 0), ("tle", "rex", 6), ("spm", "rex", 1),
  ("spe", "rex", 0), ("om1", "rex", 1), ("omb", "rex", 0), ("eoe", "rex", 0), ("eoc", "rex", 9),
  ("eos", "rex", 0), ("fin", "rex", 1), ("fic", "rex", 13), ("fca", "rex", 3), ("tdm", "rex", 0),
  ("tdc", "rex", 12), ("dft", "rex", 0), ("drc", "rex", 3), ("inr", "rex", 11), ("j25", "rex", 3),
  ("fdn", "rex", 0), ("fdc", "rex", 13), ("mb2", "rex", 15), ("eb2", "rex", 0), ("dsk", "rex", 0),
  ("dsc", "rex", 14), ("blb", "rex", 0), ("blc", "rex", 15), ("acr", "rex", 9), ("m3c", "rex", 35),
  ("mh3", "rex", 29), ("otj", "rex", 0), ("otp", "rex", 0), ("otc", "rex", 16), ("big", "rex", 1),
  ("pip", "rex", 12), ("mkm", "rex", 1), ("clu", "rex", 6), ("mkc", "rex", 5), ("rvr", "rex", 7),
  ("lcc", "rex", 26), ("lci", "rex", 9), ("hobhoc", "ltr", 88), ("msh", "ltr", 6), ("fra", "ltr", 7),
  ("frc", "ltr", 4), ("trk", "ltr", 5), ("trc", "ltr", 15), ("sds", "ltr", 5), ("mbc", "ltr", 12),
  ("mba", "ltr", 0), ("spg", "ltr", 5), ("slz", "ltr", 5), ("prm", "ltr", 3), ("msc", "ltr", 13),
  ("mar", "ltr", 6), ("sos", "ltr", 5), ("soc", "ltr", 30), ("soa", "ltr", 1), ("tmt", "ltr", 3),
  ("tmc", "ltr", 7), ("pza", "ltr", 1), ("ecl", "ltr", 5), ("ecc", "ltr", 7), ("tla", "ltr", 11),
  ("tle", "ltr", 12), ("spm", "ltr", 1), ("spe", "ltr", 0), ("om1", "ltr", 0), ("omb", "ltr", 1),
  ("eoe", "ltr", 6), ("eoc", "ltr", 10), ("eos", "ltr", 0), ("fin", "ltr", 5), ("fic", "ltr", 16),
  ("fca", "ltr", 4), ("tdm", "ltr", 6), ("tdc", "ltr", 10), ("dft", "ltr", 3), ("drc", "ltr", 10),
  ("inr", "ltr", 7), ("j25", "ltr", 17), ("fdn", "ltr", 14), ("fdc", "ltr", 6), ("mb2", "ltr", 3),
  ("eb2", "ltr", 0), ("dsk", "ltr", 3), ("dsc", "ltr", 10), ("blb", "ltr", 16), ("blc", "ltr", 19),
  ("acr", "ltr", 7), ("m3c", "ltr", 11), ("mh3", "ltr", 11), ("otj", "ltr", 8), ("otp", "ltr", 4),
  ("otc", "ltr", 11), ("big", "ltr", 7), ("pip", "ltr", 13), ("mkm", "ltr", 8), ("clu", "ltr", 18),
  ("mkc", "ltr", 17), ("rvr", "ltr", 4), ("lcc", "ltr", 15), ("lci", "ltr", 6), ("rex", "ltr", 1),
  ("hobhoc", "ltc", 113), ("msh", "ltc", 8), ("fra", "ltc", 15), ("frc", "ltc", 51), ("trk", "ltc", 12),
  ("trc", "ltc", 134), ("sds", "ltc", 11), ("mbc", "ltc", 31), ("mba", "ltc", 0), ("spg", "ltc", 48),
  ("slz", "ltc", 40), ("prm", "ltc", 13), ("msc", "ltc", 140), ("mar", "ltc", 48), ("sos", "ltc", 34),
  ("soc", "ltc", 119), ("soa", "ltc", 37), ("tmt", "ltc", 8), ("tmc", "ltc", 48), ("pza", "ltc", 6),
  ("ecl", "ltc", 12), ("ecc", "ltc", 56), ("tla", "ltc", 19), ("tle", "ltc", 53), ("spm", "ltc", 2),
  ("spe", "ltc", 0), ("om1", "ltc", 1), ("omb", "ltc", 29), ("eoe", "ltc", 10), ("eoc", "ltc", 41),
  ("eos", "ltc", 9), ("fin", "ltc", 18), ("fic", "ltc", 122), ("fca", "ltc", 21), ("tdm", "ltc", 10),
  ("tdc", "ltc", 128), ("dft", "ltc", 0), ("drc", "ltc", 51), ("inr", "ltc", 27), ("j25", "ltc", 76),
  ("fdn", "ltc", 49), ("fdc", "ltc", 69), ("mb2", "ltc", 79), ("eb2", "ltc", 0), ("dsk", "ltc", 4),
  ("dsc", "ltc", 125), ("blb", "ltc", 16), ("blc", "ltc", 104), ("acr", "ltc", 12), ("m3c", "ltc", 104),
  ("mh3", "ltc", 52), ("otj", "ltc", 16), ("otp", "ltc", 21), ("otc", "ltc", 124), ("big", "ltc", 10),
  ("pip", "ltc", 79), ("mkm", "ltc", 4), ("clu", "ltc", 43), ("mkc", "ltc", 132), ("rvr", "ltc", 26),
  ("lcc", "ltc", 152), ("lci", "ltc", 16), ("rex", "ltc", 17), ("ltr", "ltc", 39), ("hobhoc", "who", 38),
  ("msh", "who", 9), ("fra", "who", 17), ("frc", "who", 43), ("trk", "who", 8), ("trc", "who", 105),
  ("sds", "who", 6), ("mbc", "who", 20), ("mba", "who", 2), ("spg", "who", 54), ("slz", "who", 34)
]

private def expectedSetPairOverlapsChunk5 : Array (String × String × Nat) := #[
  ("prm", "who", 19), ("msc", "who", 123), ("mar", "who", 39), ("sos", "who", 20), ("soc", "who", 128),
  ("soa", "who", 42), ("tmt", "who", 5), ("tmc", "who", 33), ("pza", "who", 13), ("ecl", "who", 11),
  ("ecc", "who", 44), ("tla", "who", 20), ("tle", "who", 49), ("spm", "who", 2), ("spe", "who", 0),
  ("om1", "who", 2), ("omb", "who", 19), ("eoe", "who", 6), ("eoc", "who", 44), ("eos", "who", 7),
  ("fin", "who", 35), ("fic", "who", 126), ("fca", "who", 9), ("tdm", "who", 8), ("tdc", "who", 115),
  ("dft", "who", 0), ("drc", "who", 55), ("inr", "who", 21), ("j25", "who", 47), ("fdn", "who", 20),
  ("fdc", "who", 61), ("mb2", "who", 64), ("eb2", "who", 0), ("dsk", "who", 1), ("dsc", "who", 110),
  ("blb", "who", 6), ("blc", "who", 113), ("acr", "who", 16), ("m3c", "who", 101), ("mh3", "who", 70),
  ("otj", "who", 9), ("otp", "who", 18), ("otc", "who", 118), ("big", "who", 5), ("pip", "who", 80),
  ("mkm", "who", 0), ("clu", "who", 36), ("mkc", "who", 101), ("rvr", "who", 29), ("lcc", "who", 131),
  ("lci", "who", 26), ("rex", "who", 16), ("ltr", "who", 10), ("ltc", "who", 124), ("hobhoc", "woe", 16),
  ("msh", "woe", 4), ("fra", "woe", 6), ("frc", "woe", 3), ("trk", "woe", 5), ("trc", "woe", 3),
  ("sds", "woe", 0), ("mbc", "woe", 5), ("mba", "woe", 2), ("spg", "woe", 14), ("slz", "woe", 2),
  ("prm", "woe", 4), ("msc", "woe", 7), ("mar", "woe", 12), ("sos", "woe", 5), ("soc", "woe", 33),
  ("soa", "woe", 11), ("tmt", "woe", 6), ("tmc", "woe", 4), ("pza", "woe", 1), ("ecl", "woe", 6),
  ("ecc", "woe", 4), ("tla", "woe", 11), ("tle", "woe", 5), ("spm", "woe", 4), ("spe", "woe", 0),
  ("om1", "woe", 3), ("omb", "woe", 1), ("eoe", "woe", 2), ("eoc", "woe", 0), ("eos", "woe", 2),
  ("fin", "woe", 17), ("fic", "woe", 15), ("fca", "woe", 3), ("tdm", "woe", 6), ("tdc", "woe", 5),
  ("dft", "woe", 0), ("drc", "woe", 15), ("inr", "woe", 2), ("j25", "woe", 15), ("fdn", "woe", 14),
  ("fdc", "woe", 7), ("mb2", "woe", 2), ("eb2", "woe", 0), ("dsk", "woe", 3), ("dsc", "woe", 17),
  ("blb", "woe", 15), ("blc", "woe", 19), ("acr", "woe", 3), ("m3c", "woe", 4), ("mh3", "woe", 27),
  ("otj", "woe", 6), ("otp", "woe", 4), ("otc", "woe", 2), ("big", "woe", 5), ("pip", "woe", 7),
  ("mkm", "woe", 7), ("clu", "woe", 9), ("mkc", "woe", 8), ("rvr", "woe", 5), ("lcc", "woe", 16),
  ("lci", "woe", 20), ("rex", "woe", 0), ("ltr", "woe", 12), ("ltc", "woe", 10), ("who", "woe", 16),
  ("hobhoc", "woc", 12), ("msh", "woc", 0), ("fra", "woc", 0), ("frc", "woc", 33), ("trk", "woc", 2),
  ("trc", "woc", 62), ("sds", "woc", 1), ("mbc", "woc", 30), ("mba", "woc", 0), ("spg", "woc", 22),
  ("slz", "woc", 11), ("prm", "woc", 2), ("msc", "woc", 55), ("mar", "woc", 15), ("sos", "woc", 1),
  ("soc", "woc", 97), ("soa", "woc", 9), ("tmt", "woc", 2), ("tmc", "woc", 25), ("pza", "woc", 0),
  ("ecl", "woc", 3), ("ecc", "woc", 54), ("tla", "woc", 4), ("tle", "woc", 13), ("spm", "woc", 0),
  ("spe", "woc", 0), ("om1", "woc", 0), ("omb", "woc", 1), ("eoe", "woc", 0), ("eoc", "woc", 17),
  ("eos", "woc", 0), ("fin", "woc", 13), ("fic", "woc", 65), ("fca", "woc", 5), ("tdm", "woc", 0),
  ("tdc", "woc", 78), ("dft", "woc", 0), ("drc", "woc", 54), ("inr", "woc", 0), ("j25", "woc", 21),
  ("fdn", "woc", 10), ("fdc", "woc", 42), ("mb2", "woc", 19), ("eb2", "woc", 0), ("dsk", "woc", 5),
  ("dsc", "woc", 68), ("blb", "woc", 6), ("blc", "woc", 63), ("acr", "woc", 6), ("m3c", "woc", 53),
  ("mh3", "woc", 35), ("otj", "woc", 3), ("otp", "woc", 5), ("otc", "woc", 58), ("big", "woc", 6),
  ("pip", "woc", 37), ("mkm", "woc", 3), ("clu", "woc", 11), ("mkc", "woc", 70), ("rvr", "woc", 5),
  ("lcc", "woc", 72), ("lci", "woc", 14), ("rex", "woc", 4), ("ltr", "woc", 8), ("ltc", "woc", 59),
  ("who", "woc", 49), ("woe", "woc", 25), ("hobhoc", "wot", 3), ("msh", "wot", 4), ("fra", "wot", 3),
  ("frc", "wot", 1), ("trk", "wot", 0), ("trc", "wot", 4), ("sds", "wot", 0), ("mbc", "wot", 2),
  ("mba", "wot", 0), ("spg", "wot", 7), ("slz", "wot", 4), ("prm", "wot", 2), ("msc", "wot", 4),
  ("mar", "wot", 18), ("sos", "wot", 0), ("soc", "wot", 10), ("soa", "wot", 0), ("tmt", "wot", 3),
  ("tmc", "wot", 2), ("pza", "wot", 5), ("ecl", "wot", 4), ("ecc", "wot", 8), ("tla", "wot", 0),
  ("tle", "wot", 3), ("spm", "wot", 1), ("spe", "wot", 0), ("om1", "wot", 1), ("omb", "wot", 6),
  ("eoe", "wot", 0), ("eoc", "wot", 0), ("eos", "wot", 2), ("fin", "wot", 0), ("fic", "wot", 5),
  ("fca", "wot", 4), ("tdm", "wot", 1), ("tdc", "wot", 2), ("dft", "wot", 0), ("drc", "wot", 0),
  ("inr", "wot", 4), ("j25", "wot", 2), ("fdn", "wot", 16), ("fdc", "wot", 17), ("mb2", "wot", 14),
  ("eb2", "wot", 0), ("dsk", "wot", 5), ("dsc", "wot", 6), ("blb", "wot", 1), ("blc", "wot", 10),
  ("acr", "wot", 3), ("m3c", "wot", 10), ("mh3", "wot", 5), ("otj", "wot", 1), ("otp", "wot", 2),
  ("otc", "wot", 7), ("big", "wot", 3), ("pip", "wot", 6), ("mkm", "wot", 2), ("clu", "wot", 4),
  ("mkc", "wot", 1), ("rvr", "wot", 15), ("lcc", "wot", 11), ("lci", "wot", 0), ("rex", "wot", 0),
  ("ltr", "wot", 0), ("ltc", "wot", 18), ("who", "wot", 12), ("woe", "wot", 0), ("woc", "wot", 3),
  ("hobhoc", "cmm", 54), ("msh", "cmm", 12), ("fra", "cmm", 26), ("frc", "cmm", 65), ("trk", "cmm", 14),
  ("trc", "cmm", 137), ("sds", "cmm", 28), ("mbc", "cmm", 40), ("mba", "cmm", 0), ("spg", "cmm", 95),
  ("slz", "cmm", 87), ("prm", "cmm", 9), ("msc", "cmm", 162), ("mar", "cmm", 43), ("sos", "cmm", 17),
  ("soc", "cmm", 220), ("soa", "cmm", 37), ("tmt", "cmm", 9), ("tmc", "cmm", 36), ("pza", "cmm", 8),
  ("ecl", "cmm", 18), ("ecc", "cmm", 131), ("tla", "cmm", 20), ("tle", "cmm", 79), ("spm", "cmm", 10),
  ("spe", "cmm", 0), ("om1", "cmm", 8), ("omb", "cmm", 27), ("eoe", "cmm", 11), ("eoc", "cmm", 80),
  ("eos", "cmm", 20), ("fin", "cmm", 48), ("fic", "cmm", 175), ("fca", "cmm", 63), ("tdm", "cmm", 14),
  ("tdc", "cmm", 180), ("dft", "cmm", 4), ("drc", "cmm", 118), ("inr", "cmm", 29), ("j25", "cmm", 122),
  ("fdn", "cmm", 73), ("fdc", "cmm", 171), ("mb2", "cmm", 92), ("eb2", "cmm", 0), ("dsk", "cmm", 9),
  ("dsc", "cmm", 219), ("blb", "cmm", 16), ("blc", "cmm", 161), ("acr", "cmm", 13), ("m3c", "cmm", 209),
  ("mh3", "cmm", 97), ("otj", "cmm", 21), ("otp", "cmm", 44), ("otc", "cmm", 204), ("big", "cmm", 5),
  ("pip", "cmm", 101), ("mkm", "cmm", 14), ("clu", "cmm", 56), ("mkc", "cmm", 222), ("rvr", "cmm", 45),
  ("lcc", "cmm", 220), ("lci", "cmm", 32), ("rex", "cmm", 9), ("ltr", "cmm", 21), ("ltc", "cmm", 189),
  ("who", "cmm", 132), ("woe", "cmm", 22), ("woc", "cmm", 107), ("wot", "cmm", 29), ("hobhoc", "mat", 8),
  ("msh", "mat", 2), ("fra", "mat", 7), ("frc", "mat", 0), ("trk", "mat", 4), ("trc", "mat", 4),
  ("sds", "mat", 3), ("mbc", "mat", 4), ("mba", "mat", 0), ("spg", "mat", 4), ("slz", "mat", 3),
  ("prm", "mat", 2), ("msc", "mat", 6), ("mar", "mat", 11), ("sos", "mat", 0), ("soc", "mat", 17),
  ("soa", "mat", 6), ("tmt", "mat", 2), ("tmc", "mat", 1), ("pza", "mat", 0), ("ecl", "mat", 10),
  ("ecc", "mat", 3), ("tla", "mat", 3), ("tle", "mat", 12), ("spm", "mat", 1), ("spe", "mat", 0),
  ("om1", "mat", 1), ("omb", "mat", 0), ("eoe", "mat", 6), ("eoc", "mat", 3), ("eos", "mat", 0),
  ("fin", "mat", 5), ("fic", "mat", 14), ("fca", "mat", 2), ("tdm", "mat", 3), ("tdc", "mat", 18),
  ("dft", "mat", 3), ("drc", "mat", 5), ("inr", "mat", 11), ("j25", "mat", 20), ("fdn", "mat", 8),
  ("fdc", "mat", 3), ("mb2", "mat", 19), ("eb2", "mat", 0), ("dsk", "mat", 1), ("dsc", "mat", 4),
  ("blb", "mat", 8), ("blc", "mat", 12), ("acr", "mat", 3), ("m3c", "mat", 13), ("mh3", "mat", 17),
  ("otj", "mat", 11), ("otp", "mat", 11), ("otc", "mat", 9), ("big", "mat", 5), ("pip", "mat", 16),
  ("mkm", "mat", 2), ("clu", "mat", 11), ("mkc", "mat", 12), ("rvr", "mat", 8), ("lcc", "mat", 10),
  ("lci", "mat", 2), ("rex", "mat", 0), ("ltr", "mat", 9), ("ltc", "mat", 6), ("who", "mat", 11),
  ("woe", "mat", 3), ("woc", "mat", 4), ("wot", "mat", 1), ("cmm", "mat", 7), ("hobhoc", "moc", 34),
  ("msh", "moc", 11), ("fra", "moc", 20), ("frc", "moc", 44), ("trk", "moc", 11), ("trc", "moc", 107),
  ("sds", "moc", 10), ("mbc", "moc", 33), ("mba", "moc", 2), ("spg", "moc", 76), ("slz", "moc", 33),
  ("prm", "moc", 9), ("msc", "moc", 101), ("mar", "moc", 41), ("sos", "moc", 14), ("soc", "moc", 140),
  ("soa", "moc", 31), ("tmt", "moc", 11), ("tmc", "moc", 36), ("pza", "moc", 5), ("ecl", "moc", 21),
  ("ecc", "moc", 77), ("tla", "moc", 14), ("tle", "moc", 44), ("spm", "moc", 4), ("spe", "moc", 0),
  ("om1", "moc", 2), ("omb", "moc", 12), ("eoe", "moc", 11), ("eoc", "moc", 59), ("eos", "moc", 3),
  ("fin", "moc", 37), ("fic", "moc", 184), ("fca", "moc", 49), ("tdm", "moc", 6), ("tdc", "moc", 135),
  ("dft", "moc", 3), ("drc", "moc", 106), ("inr", "moc", 34), ("j25", "moc", 87), ("fdn", "moc", 63),
  ("fdc", "moc", 113), ("mb2", "moc", 36), ("eb2", "moc", 0), ("dsk", "moc", 6), ("dsc", "moc", 131),
  ("blb", "moc", 15), ("blc", "moc", 145), ("acr", "moc", 9), ("m3c", "moc", 125), ("mh3", "moc", 73),
  ("otj", "moc", 20), ("otp", "moc", 23), ("otc", "moc", 118), ("big", "moc", 11), ("pip", "moc", 93),
  ("mkm", "moc", 9), ("clu", "moc", 57), ("mkc", "moc", 197), ("rvr", "moc", 46), ("lcc", "moc", 206),
  ("lci", "moc", 23), ("rex", "moc", 11), ("ltr", "moc", 10), ("ltc", "moc", 146), ("who", "moc", 121),
  ("woe", "moc", 18), ("woc", "moc", 80), ("wot", "moc", 4), ("cmm", "moc", 248), ("mat", "moc", 15),
  ("hobhoc", "mul", 11), ("msh", "mul", 3), ("fra", "mul", 9), ("frc", "mul", 1), ("trk", "mul", 3),
  ("trc", "mul", 5), ("sds", "mul", 9), ("mbc", "mul", 4), ("mba", "mul", 0), ("spg", "mul", 13),
  ("slz", "mul", 13), ("prm", "mul", 2), ("msc", "mul", 13), ("mar", "mul", 15), ("sos", "mul", 9),
  ("soc", "mul", 33), ("soa", "mul", 1), ("tmt", "mul", 3), ("tmc", "mul", 1), ("pza", "mul", 8),
  ("ecl", "mul", 6), ("ecc", "mul", 38), ("tla", "mul", 4), ("tle", "mul", 13), ("spm", "mul", 2),
  ("spe", "mul", 0), ("om1", "mul", 1), ("omb", "mul", 10), ("eoe", "mul", 2), ("eoc", "mul", 16),
  ("eos", "mul", 2), ("fin", "mul", 9), ("fic", "mul", 10), ("fca", "mul", 28), ("tdm", "mul", 2)
]

private def expectedSetPairOverlapsChunk6 : Array (String × String × Nat) := #[
  ("tdc", "mul", 16), ("dft", "mul", 0), ("drc", "mul", 6), ("inr", "mul", 6), ("j25", "mul", 24),
  ("fdn", "mul", 8), ("fdc", "mul", 19), ("mb2", "mul", 41), ("eb2", "mul", 0), ("dsk", "mul", 2),
  ("dsc", "mul", 25), ("blb", "mul", 5), ("blc", "mul", 21), ("acr", "mul", 0), ("m3c", "mul", 33),
  ("mh3", "mul", 29), ("otj", "mul", 5), ("otp", "mul", 10), ("otc", "mul", 29), ("big", "mul", 2),
  ("pip", "mul", 14), ("mkm", "mul", 4), ("clu", "mul", 4), ("mkc", "mul", 4), ("rvr", "mul", 13),
  ("lcc", "mul", 24), ("lci", "mul", 4), ("rex", "mul", 9), ("ltr", "mul", 3), ("ltc", "mul", 20),
  ("who", "mul", 15), ("woe", "mul", 4), ("woc", "mul", 1), ("wot", "mul", 1), ("cmm", "mul", 64),
  ("mat", "mul", 1), ("moc", "mul", 15), ("hobhoc", "mom", 10), ("msh", "mom", 2), ("fra", "mom", 8),
  ("frc", "mom", 1), ("trk", "mom", 7), ("trc", "mom", 12), ("sds", "mom", 0), ("mbc", "mom", 1),
  ("mba", "mom", 0), ("spg", "mom", 11), ("slz", "mom", 2), ("prm", "mom", 0), ("msc", "mom", 12),
  ("mar", "mom", 22), ("sos", "mom", 3), ("soc", "mom", 34), ("soa", "mom", 13), ("tmt", "mom", 6),
  ("tmc", "mom", 1), ("pza", "mom", 0), ("ecl", "mom", 12), ("ecc", "mom", 2), ("tla", "mom", 4),
  ("tle", "mom", 4), ("spm", "mom", 3), ("spe", "mom", 0), ("om1", "mom", 3), ("omb", "mom", 9),
  ("eoe", "mom", 8), ("eoc", "mom", 8), ("eos", "mom", 2), ("fin", "mom", 10), ("fic", "mom", 16),
  ("fca", "mom", 4), ("tdm", "mom", 3), ("tdc", "mom", 29), ("dft", "mom", 0), ("drc", "mom", 3),
  ("inr", "mom", 20), ("j25", "mom", 22), ("fdn", "mom", 17), ("fdc", "mom", 9), ("mb2", "mom", 11),
  ("eb2", "mom", 0), ("dsk", "mom", 3), ("dsc", "mom", 14), ("blb", "mom", 7), ("blc", "mom", 20),
  ("acr", "mom", 0), ("m3c", "mom", 11), ("mh3", "mom", 16), ("otj", "mom", 13), ("otp", "mom", 4),
  ("otc", "mom", 13), ("big", "mom", 3), ("pip", "mom", 17), ("mkm", "mom", 2), ("clu", "mom", 9),
  ("mkc", "mom", 20), ("rvr", "mom", 13), ("lcc", "mom", 21), ("lci", "mom", 4), ("rex", "mom", 0),
  ("ltr", "mom", 0), ("ltc", "mom", 16), ("who", "mom", 17), ("woe", "mom", 2), ("woc", "mom", 6),
  ("wot", "mom", 2), ("cmm", "mom", 15), ("mat", "mom", 16), ("moc", "mom", 28), ("mul", "mom", 4),
  ("hobhoc", "sis", 8), ("msh", "sis", 0), ("fra", "sis", 7), ("frc", "sis", 7), ("trk", "sis", 0),
  ("trc", "sis", 7), ("sds", "sis", 0), ("mbc", "sis", 0), ("mba", "sis", 2), ("spg", "sis", 0),
  ("slz", "sis", 2), ("prm", "sis", 6), ("msc", "sis", 10), ("mar", "sis", 8), ("sos", "sis", 9),
  ("soc", "sis", 10), ("soa", "sis", 6), ("tmt", "sis", 1), ("tmc", "sis", 0), ("pza", "sis", 0),
  ("ecl", "sis", 4), ("ecc", "sis", 0), ("tla", "sis", 11), ("tle", "sis", 10), ("spm", "sis", 0),
  ("spe", "sis", 0), ("om1", "sis", 0), ("omb", "sis", 1), ("eoe", "sis", 0), ("eoc", "sis", 0),
  ("eos", "sis", 0), ("fin", "sis", 7), ("fic", "sis", 11), ("fca", "sis", 0), ("tdm", "sis", 1),
  ("tdc", "sis", 14), ("dft", "sis", 0), ("drc", "sis", 3), ("inr", "sis", 60), ("j25", "sis", 14),
  ("fdn", "sis", 7), ("fdc", "sis", 7), ("mb2", "sis", 8), ("eb2", "sis", 0), ("dsk", "sis", 0),
  ("dsc", "sis", 13), ("blb", "sis", 0), ("blc", "sis", 3), ("acr", "sis", 0), ("m3c", "sis", 10),
  ("mh3", "sis", 8), ("otj", "sis", 9), ("otp", "sis", 6), ("otc", "sis", 9), ("big", "sis", 0),
  ("pip", "sis", 1), ("mkm", "sis", 0), ("clu", "sis", 8), ("mkc", "sis", 9), ("rvr", "sis", 5),
  ("lcc", "sis", 8), ("lci", "sis", 7), ("rex", "sis", 0), ("ltr", "sis", 2), ("ltc", "sis", 16),
  ("who", "sis", 16), ("woe", "sis", 0), ("woc", "sis", 0), ("wot", "sis", 0), ("cmm", "sis", 15),
  ("mat", "sis", 0), ("moc", "sis", 13), ("mul", "sis", 0), ("mom", "sis", 1), ("hobhoc", "sir", 7),
  ("msh", "sir", 6), ("fra", "sir", 1), ("frc", "sir", 0), ("trk", "sir", 3), ("trc", "sir", 28),
  ("sds", "sir", 3), ("mbc", "sir", 3), ("mba", "sir", 0), ("spg", "sir", 10), ("slz", "sir", 12),
  ("prm", "sir", 0), ("msc", "sir", 31), ("mar", "sir", 3), ("sos", "sir", 1), ("soc", "sir", 27),
  ("soa", "sir", 7), ("tmt", "sir", 2), ("tmc", "sir", 1), ("pza", "sir", 0), ("ecl", "sir", 3),
  ("ecc", "sir", 7), ("tla", "sir", 10), ("tle", "sir", 16), ("spm", "sir", 1), ("spe", "sir", 0),
  ("om1", "sir", 1), ("omb", "sir", 1), ("eoe", "sir", 11), ("eoc", "sir", 10), ("eos", "sir", 0),
  ("fin", "sir", 4), ("fic", "sir", 48), ("fca", "sir", 2), ("tdm", "sir", 3), ("tdc", "sir", 18),
  ("dft", "sir", 3), ("drc", "sir", 7), ("inr", "sir", 231), ("j25", "sir", 39), ("fdn", "sir", 16),
  ("fdc", "sir", 17), ("mb2", "sir", 19), ("eb2", "sir", 0), ("dsk", "sir", 2), ("dsc", "sir", 21),
  ("blb", "sir", 6), ("blc", "sir", 17), ("acr", "sir", 0), ("m3c", "sir", 41), ("mh3", "sir", 26),
  ("otj", "sir", 3), ("otp", "sir", 35), ("otc", "sir", 17), ("big", "sir", 0), ("pip", "sir", 10),
  ("mkm", "sir", 6), ("clu", "sir", 6), ("mkc", "sir", 28), ("rvr", "sir", 9), ("lcc", "sir", 23),
  ("lci", "sir", 1), ("rex", "sir", 11), ("ltr", "sir", 3), ("ltc", "sir", 27), ("who", "sir", 23),
  ("woe", "sir", 1), ("woc", "sir", 10), ("wot", "sir", 2), ("cmm", "sir", 29), ("mat", "sir", 11),
  ("moc", "sir", 30), ("mul", "sir", 3), ("mom", "sir", 4), ("sis", "sir", 1), ("hobhoc", "one", 9),
  ("msh", "one", 5), ("fra", "one", 20), ("frc", "one", 14), ("trk", "one", 5), ("trc", "one", 11),
  ("sds", "one", 10), ("mbc", "one", 8), ("mba", "one", 0), ("spg", "one", 1), ("slz", "one", 7),
  ("prm", "one", 6), ("msc", "one", 16), ("mar", "one", 10), ("sos", "one", 11), ("soc", "one", 18),
  ("soa", "one", 5), ("tmt", "one", 4), ("tmc", "one", 2), ("pza", "one", 3), ("ecl", "one", 12),
  ("ecc", "one", 15), ("tla", "one", 12), ("tle", "one", 7), ("spm", "one", 3), ("spe", "one", 0),
  ("om1", "one", 1), ("omb", "one", 3), ("eoe", "one", 6), ("eoc", "one", 9), ("eos", "one", 1),
  ("fin", "one", 14), ("fic", "one", 16), ("fca", "one", 9), ("tdm", "one", 7), ("tdc", "one", 12),
  ("dft", "one", 0), ("drc", "one", 3), ("inr", "one", 9), ("j25", "one", 17), ("fdn", "one", 11),
  ("fdc", "one", 15), ("mb2", "one", 9), ("eb2", "one", 0), ("dsk", "one", 4), ("dsc", "one", 14),
  ("blb", "one", 6), ("blc", "one", 10), ("acr", "one", 1), ("m3c", "one", 15), ("mh3", "one", 14),
  ("otj", "one", 14), ("otp", "one", 14), ("otc", "one", 18), ("big", "one", 2), ("pip", "one", 14),
  ("mkm", "one", 7), ("clu", "one", 13), ("mkc", "one", 10), ("rvr", "one", 8), ("lcc", "one", 14),
  ("lci", "one", 9), ("rex", "one", 0), ("ltr", "one", 15), ("ltc", "one", 18), ("who", "one", 7),
  ("woe", "one", 9), ("woc", "one", 2), ("wot", "one", 0), ("cmm", "one", 19), ("mat", "one", 2),
  ("moc", "one", 20), ("mul", "one", 13), ("mom", "one", 1), ("sis", "one", 6), ("sir", "one", 0)
]

private def expectedSetPairOverlapsChunk7 : Array (String × String × Nat) := #[
  ("hobhoc", "onc", 16), ("msh", "onc", 2), ("fra", "onc", 20), ("frc", "onc", 56), ("trk", "onc", 5),
  ("trc", "onc", 64), ("sds", "onc", 6), ("mbc", "onc", 27), ("mba", "onc", 0), ("spg", "onc", 27),
  ("slz", "onc", 27), ("prm", "onc", 5), ("msc", "onc", 94), ("mar", "onc", 22), ("sos", "onc", 10),
  ("soc", "onc", 61), ("soa", "onc", 17), ("tmt", "onc", 1), ("tmc", "onc", 26), ("pza", "onc", 2),
  ("ecl", "onc", 14), ("ecc", "onc", 52), ("tla", "onc", 8), ("tle", "onc", 22), ("spm", "onc", 2),
  ("spe", "onc", 0), ("om1", "onc", 2), ("omb", "onc", 8), ("eoe", "onc", 7), ("eoc", "onc", 42),
  ("eos", "onc", 1), ("fin", "onc", 11), ("fic", "onc", 89), ("fca", "onc", 17), ("tdm", "onc", 4),
  ("tdc", "onc", 78), ("dft", "onc", 3), ("drc", "onc", 36), ("inr", "onc", 23), ("j25", "onc", 34),
  ("fdn", "onc", 21), ("fdc", "onc", 52), ("mb2", "onc", 30), ("eb2", "onc", 0), ("dsk", "onc", 2),
  ("dsc", "onc", 63), ("blb", "onc", 5), ("blc", "onc", 79), ("acr", "onc", 8), ("m3c", "onc", 64),
  ("mh3", "onc", 19), ("otj", "onc", 11), ("otp", "onc", 28), ("otc", "onc", 73), ("big", "onc", 3),
  ("pip", "onc", 58), ("mkm", "onc", 2), ("clu", "onc", 24), ("mkc", "onc", 80), ("rvr", "onc", 25),
  ("lcc", "onc", 83), ("lci", "onc", 6), ("rex", "onc", 5), ("ltr", "onc", 8), ("ltc", "onc", 68),
  ("who", "onc", 61), ("woe", "onc", 2), ("woc", "onc", 46), ("wot", "onc", 1), ("cmm", "onc", 100),
  ("mat", "onc", 10), ("moc", "onc", 104), ("mul", "onc", 9), ("mom", "onc", 9), ("sis", "onc", 9),
  ("sir", "onc", 17), ("one", "onc", 25)
]

private def expectedSetPairOverlapsChunk8 : Array (String × String × Nat) := #[
  ("hobhoc", "dmr", 16), ("msh", "dmr", 3), ("fra", "dmr", 19), ("frc", "dmr", 8), ("trk", "dmr", 6),
  ("trc", "dmr", 24), ("sds", "dmr", 6), ("mbc", "dmr", 4), ("mba", "dmr", 0), ("spg", "dmr", 21),
  ("slz", "dmr", 19), ("prm", "dmr", 7), ("msc", "dmr", 24), ("mar", "dmr", 22), ("sos", "dmr", 8),
  ("soc", "dmr", 35), ("soa", "dmr", 25), ("tmt", "dmr", 6), ("tmc", "dmr", 0), ("pza", "dmr", 1),
  ("ecl", "dmr", 16), ("ecc", "dmr", 10), ("tla", "dmr", 10), ("tle", "dmr", 23), ("spm", "dmr", 2),
  ("spe", "dmr", 0), ("om1", "dmr", 1), ("omb", "dmr", 6), ("eoe", "dmr", 9), ("eoc", "dmr", 18),
  ("eos", "dmr", 4), ("fin", "dmr", 16), ("fic", "dmr", 35), ("fca", "dmr", 16), ("tdm", "dmr", 7),
  ("tdc", "dmr", 32), ("dft", "dmr", 3), ("drc", "dmr", 9), ("inr", "dmr", 21), ("j25", "dmr", 46),
  ("fdn", "dmr", 25), ("fdc", "dmr", 25), ("mb2", "dmr", 43), ("eb2", "dmr", 0), ("dsk", "dmr", 3),
  ("dsc", "dmr", 25), ("blb", "dmr", 6), ("blc", "dmr", 33), ("acr", "dmr", 2), ("m3c", "dmr", 39),
  ("mh3", "dmr", 44), ("otj", "dmr", 12), ("otp", "dmr", 24), ("otc", "dmr", 36), ("big", "dmr", 1),
  ("pip", "dmr", 26), ("mkm", "dmr", 4), ("clu", "dmr", 21), ("mkc", "dmr", 46), ("rvr", "dmr", 23),
  ("lcc", "dmr", 30), ("lci", "dmr", 7), ("rex", "dmr", 1), ("ltr", "dmr", 4), ("ltc", "dmr", 24),
  ("who", "dmr", 25), ("woe", "dmr", 1), ("woc", "dmr", 7), ("wot", "dmr", 3), ("cmm", "dmr", 58),
  ("mat", "dmr", 17), ("moc", "dmr", 39), ("mul", "dmr", 11), ("mom", "dmr", 14), ("sis", "dmr", 7),
  ("sir", "dmr", 14), ("one", "dmr", 13), ("onc", "dmr", 26)
]

private def expectedSetPairOverlapsChunk9 : Array (String × String × Nat) := #[
  ("hobhoc", "j22", 14), ("msh", "j22", 7), ("fra", "j22", 17), ("frc", "j22", 14), ("trk", "j22", 7),
  ("trc", "j22", 21), ("sds", "j22", 6), ("mbc", "j22", 6), ("mba", "j22", 0), ("spg", "j22", 28),
  ("slz", "j22", 18), ("prm", "j22", 10), ("msc", "j22", 29), ("mar", "j22", 36), ("sos", "j22", 9),
  ("soc", "j22", 56), ("soa", "j22", 16), ("tmt", "j22", 9), ("tmc", "j22", 5), ("pza", "j22", 4),
  ("ecl", "j22", 22), ("ecc", "j22", 19), ("tla", "j22", 19), ("tle", "j22", 16), ("spm", "j22", 4),
  ("spe", "j22", 0), ("om1", "j22", 2), ("omb", "j22", 5), ("eoe", "j22", 9), ("eoc", "j22", 19),
  ("eos", "j22", 9), ("fin", "j22", 18), ("fic", "j22", 39), ("fca", "j22", 31), ("tdm", "j22", 8),
  ("tdc", "j22", 47), ("dft", "j22", 9), ("drc", "j22", 49), ("inr", "j22", 39), ("j25", "j22", 194),
  ("fdn", "j22", 91), ("fdc", "j22", 79), ("mb2", "j22", 34), ("eb2", "j22", 0), ("dsk", "j22", 8),
  ("dsc", "j22", 43), ("blb", "j22", 15), ("blc", "j22", 40), ("acr", "j22", 4), ("m3c", "j22", 68),
  ("mh3", "j22", 38), ("otj", "j22", 18), ("otp", "j22", 15), ("otc", "j22", 57), ("big", "j22", 4),
  ("pip", "j22", 51), ("mkm", "j22", 10), ("clu", "j22", 54), ("mkc", "j22", 52), ("rvr", "j22", 44),
  ("lcc", "j22", 52), ("lci", "j22", 10), ("rex", "j22", 2), ("ltr", "j22", 11), ("ltc", "j22", 42),
  ("who", "j22", 20), ("woe", "j22", 10), ("woc", "j22", 17), ("wot", "j22", 11), ("cmm", "j22", 105),
  ("mat", "j22", 13), ("moc", "j22", 90), ("mul", "j22", 18), ("mom", "j22", 12), ("sis", "j22", 12),
  ("sir", "j22", 37), ("one", "j22", 13), ("onc", "j22", 23), ("dmr", "j22", 31)
]

private def expectedSetPairOverlapsChunk10 : Array (String × String × Nat) := #[
  ("hobhoc", "bro", 7), ("msh", "bro", 0), ("fra", "bro", 0), ("frc", "bro", 5), ("trk", "bro", 1),
  ("trc", "bro", 4), ("sds", "bro", 1), ("mbc", "bro", 1), ("mba", "bro", 0), ("spg", "bro", 3),
  ("slz", "bro", 1), ("prm", "bro", 0), ("msc", "bro", 5), ("mar", "bro", 5), ("sos", "bro", 1),
  ("soc", "bro", 7), ("soa", "bro", 2), ("tmt", "bro", 1), ("tmc", "bro", 0), ("pza", "bro", 0),
  ("ecl", "bro", 0), ("ecc", "bro", 0), ("tla", "bro", 2), ("tle", "bro", 13), ("spm", "bro", 0),
  ("spe", "bro", 0), ("om1", "bro", 0), ("omb", "bro", 3), ("eoe", "bro", 3), ("eoc", "bro", 3),
  ("eos", "bro", 2), ("fin", "bro", 6), ("fic", "bro", 8), ("fca", "bro", 7), ("tdm", "bro", 1),
  ("tdc", "bro", 11), ("dft", "bro", 2), ("drc", "bro", 2), ("inr", "bro", 2), ("j25", "bro", 12),
  ("fdn", "bro", 8), ("fdc", "bro", 3), ("mb2", "bro", 9), ("eb2", "bro", 0), ("dsk", "bro", 0),
  ("dsc", "bro", 10), ("blb", "bro", 1), ("blc", "bro", 7), ("acr", "bro", 2), ("m3c", "bro", 9),
  ("mh3", "bro", 5), ("otj", "bro", 2), ("otp", "bro", 4), ("otc", "bro", 12), ("big", "bro", 0),
  ("pip", "bro", 1), ("mkm", "bro", 2), ("clu", "bro", 3), ("mkc", "bro", 3), ("rvr", "bro", 4),
  ("lcc", "bro", 2), ("lci", "bro", 5), ("rex", "bro", 0), ("ltr", "bro", 7), ("ltc", "bro", 8),
  ("who", "bro", 3), ("woe", "bro", 0), ("woc", "bro", 3), ("wot", "bro", 2), ("cmm", "bro", 5),
  ("mat", "bro", 3), ("moc", "bro", 4), ("mul", "bro", 0), ("mom", "bro", 8), ("sis", "bro", 0),
  ("sir", "bro", 2), ("one", "bro", 4), ("onc", "bro", 0), ("dmr", "bro", 0), ("j22", "bro", 5)
]

private def expectedSetPairOverlapsChunk11 : Array (String × String × Nat) := #[
  ("hobhoc", "brr", 3), ("msh", "brr", 6), ("fra", "brr", 2), ("frc", "brr", 2), ("trk", "brr", 1),
  ("trc", "brr", 10), ("sds", "brr", 0), ("mbc", "brr", 2), ("mba", "brr", 0), ("spg", "brr", 9),
  ("slz", "brr", 6), ("prm", "brr", 0), ("msc", "brr", 11), ("mar", "brr", 0), ("sos", "brr", 0),
  ("soc", "brr", 4), ("soa", "brr", 0), ("tmt", "brr", 0), ("tmc", "brr", 1), ("pza", "brr", 0),
  ("ecl", "brr", 1), ("ecc", "brr", 1), ("tla", "brr", 1), ("tle", "brr", 3), ("spm", "brr", 0),
  ("spe", "brr", 0), ("om1", "brr", 0), ("omb", "brr", 0), ("eoe", "brr", 0), ("eoc", "brr", 4),
  ("eos", "brr", 1), ("fin", "brr", 1), ("fic", "brr", 17), ("fca", "brr", 2), ("tdm", "brr", 0),
  ("tdc", "brr", 1), ("dft", "brr", 0), ("drc", "brr", 1), ("inr", "brr", 2), ("j25", "brr", 2),
  ("fdn", "brr", 10), ("fdc", "brr", 7), ("mb2", "brr", 8), ("eb2", "brr", 0), ("dsk", "brr", 0),
  ("dsc", "brr", 3), ("blb", "brr", 0), ("blc", "brr", 11), ("acr", "brr", 0), ("m3c", "brr", 7),
  ("mh3", "brr", 3), ("otj", "brr", 1), ("otp", "brr", 0), ("otc", "brr", 3), ("big", "brr", 0),
  ("pip", "brr", 7), ("mkm", "brr", 0), ("clu", "brr", 0), ("mkc", "brr", 12), ("rvr", "brr", 3),
  ("lcc", "brr", 3), ("lci", "brr", 1), ("rex", "brr", 0), ("ltr", "brr", 2), ("ltc", "brr", 5),
  ("who", "brr", 2), ("woe", "brr", 0), ("woc", "brr", 0), ("wot", "brr", 1), ("cmm", "brr", 21),
  ("mat", "brr", 1), ("moc", "brr", 23), ("mul", "brr", 0), ("mom", "brr", 4), ("sis", "brr", 1),
  ("sir", "brr", 0), ("one", "brr", 0), ("onc", "brr", 3), ("dmr", "brr", 1), ("j22", "brr", 4),
  ("bro", "brr", 0)
]

private def expectedSetPairOverlapsChunk12 : Array (String × String × Nat) := #[
  ("hobhoc", "brc", 9), ("msh", "brc", 8), ("fra", "brc", 7), ("frc", "brc", 47), ("trk", "brc", 3),
  ("trc", "brc", 47), ("sds", "brc", 4), ("mbc", "brc", 31), ("mba", "brc", 0), ("spg", "brc", 27),
  ("slz", "brc", 16), ("prm", "brc", 7), ("msc", "brc", 71), ("mar", "brc", 20), ("sos", "brc", 6),
  ("soc", "brc", 82), ("soa", "brc", 16), ("tmt", "brc", 1), ("tmc", "brc", 32), ("pza", "brc", 0),
  ("ecl", "brc", 6), ("ecc", "brc", 35), ("tla", "brc", 6), ("tle", "brc", 32), ("spm", "brc", 2),
  ("spe", "brc", 0), ("om1", "brc", 2), ("omb", "brc", 6), ("eoe", "brc", 0), ("eoc", "brc", 45),
  ("eos", "brc", 1), ("fin", "brc", 10), ("fic", "brc", 67), ("fca", "brc", 17), ("tdm", "brc", 1),
  ("tdc", "brc", 91), ("dft", "brc", 0), ("drc", "brc", 44), ("inr", "brc", 9), ("j25", "brc", 20),
  ("fdn", "brc", 19), ("fdc", "brc", 74), ("mb2", "brc", 21), ("eb2", "brc", 0), ("dsk", "brc", 1),
  ("dsc", "brc", 68), ("blb", "brc", 1), ("blc", "brc", 61), ("acr", "brc", 5), ("m3c", "brc", 68),
  ("mh3", "brc", 22), ("otj", "brc", 10), ("otp", "brc", 7), ("otc", "brc", 79), ("big", "brc", 2),
  ("pip", "brc", 48), ("mkm", "brc", 1), ("clu", "brc", 23), ("mkc", "brc", 94), ("rvr", "brc", 11),
  ("lcc", "brc", 82), ("lci", "brc", 9), ("rex", "brc", 5), ("ltr", "brc", 11), ("ltc", "brc", 53),
  ("who", "brc", 64), ("woe", "brc", 1), ("woc", "brc", 41), ("wot", "brc", 0), ("cmm", "brc", 117),
  ("mat", "brc", 2), ("moc", "brc", 118), ("mul", "brc", 14), ("mom", "brc", 2), ("sis", "brc", 8),
  ("sir", "brc", 1), ("one", "brc", 8), ("onc", "brc", 54), ("dmr", "brc", 8), ("j22", "brc", 19),
  ("bro", "brc", 7), ("brr", "brc", 11)
]

private def expectedSetPairOverlapsChunk13 : Array (String × String × Nat) := #[
  ("hobhoc", "bot", 0), ("msh", "bot", 0), ("fra", "bot", 0), ("frc", "bot", 5), ("trk", "bot", 0),
  ("trc", "bot", 0), ("sds", "bot", 0), ("mbc", "bot", 4), ("mba", "bot", 0), ("spg", "bot", 0),
  ("slz", "bot", 0), ("prm", "bot", 0), ("msc", "bot", 4), ("mar", "bot", 0), ("sos", "bot", 0),
  ("soc", "bot", 0), ("soa", "bot", 0), ("tmt", "bot", 0), ("tmc", "bot", 0), ("pza", "bot", 0),
  ("ecl", "bot", 0), ("ecc", "bot", 4), ("tla", "bot", 0), ("tle", "bot", 0), ("spm", "bot", 0),
  ("spe", "bot", 0), ("om1", "bot", 0), ("omb", "bot", 0), ("eoe", "bot", 0), ("eoc", "bot", 0),
  ("eos", "bot", 0), ("fin", "bot", 0), ("fic", "bot", 4), ("fca", "bot", 0), ("tdm", "bot", 0),
  ("tdc", "bot", 0), ("dft", "bot", 0), ("drc", "bot", 0), ("inr", "bot", 1), ("j25", "bot", 0),
  ("fdn", "bot", 0), ("fdc", "bot", 5), ("mb2", "bot", 0), ("eb2", "bot", 0), ("dsk", "bot", 0),
  ("dsc", "bot", 0), ("blb", "bot", 0), ("blc", "bot", 0), ("acr", "bot", 0), ("m3c", "bot", 0),
  ("mh3", "bot", 0), ("otj", "bot", 0), ("otp", "bot", 0), ("otc", "bot", 0), ("big", "bot", 0),
  ("pip", "bot", 0), ("mkm", "bot", 0), ("clu", "bot", 0), ("mkc", "bot", 0), ("rvr", "bot", 0),
  ("lcc", "bot", 5), ("lci", "bot", 0), ("rex", "bot", 0), ("ltr", "bot", 0), ("ltc", "bot", 5),
  ("who", "bot", 0), ("woe", "bot", 0), ("woc", "bot", 4), ("wot", "bot", 0), ("cmm", "bot", 5),
  ("mat", "bot", 0), ("moc", "bot", 0), ("mul", "bot", 0), ("mom", "bot", 0), ("sis", "bot", 0),
  ("sir", "bot", 0), ("one", "bot", 0), ("onc", "bot", 5), ("dmr", "bot", 0), ("j22", "bot", 0),
  ("bro", "bot", 0), ("brr", "bot", 0), ("brc", "bot", 0)
]

private def expectedSetPairOverlaps : Array (String × String × Nat) :=
  #[expectedSetPairOverlapsChunk1, expectedSetPairOverlapsChunk2, expectedSetPairOverlapsChunk3, expectedSetPairOverlapsChunk4, expectedSetPairOverlapsChunk5, expectedSetPairOverlapsChunk6, expectedSetPairOverlapsChunk7, expectedSetPairOverlapsChunk8, expectedSetPairOverlapsChunk9, expectedSetPairOverlapsChunk10, expectedSetPairOverlapsChunk11, expectedSetPairOverlapsChunk12, expectedSetPairOverlapsChunk13].flatten

#guard
  let counts := setPairOverlapCounts
  expectedSetPairOverlaps.all fun (a, b, exp) =>
    counts.getD (normSetPair a b) 0 == exp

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
#guard (uniqueSpmOracleRulings.filter (fun r => r.id ≥ 4976)).size == 68
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8
#guard (uniqueOm1OracleRulings.filter (fun r => r.id ≥ 5052)).size == 43
#guard (uniqueOmbOracleRulings.filter (fun r => r.sets.all (· == "omb"))).size == 0
#guard (uniqueEoeOracleRulings.filter (fun r => r.id ≥ 5095)).size == 200
#guard (uniqueEocOracleRulings.filter (fun r => r.id ≥ 5295)).size == 126
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50
#guard (uniqueFinOracleRulings.filter (fun r => r.id ≥ 5471)).size == 296
#guard (uniqueFicOracleRulings.filter (fun r => r.id ≥ 5767)).size == 310
#guard (uniqueFcaOracleRulings.filter (fun r => r.id ≥ 6077)).size == 116
#guard (uniqueTdmOracleRulings.filter (fun r => r.id ≥ 6193)).size == 165
#guard (uniqueTdcOracleRulings.filter (fun r => r.id ≥ 6358)).size == 297
#guard (uniqueDftOracleRulings.filter (fun r => r.id ≥ 6655)).size == 71
#guard (uniqueDrcOracleRulings.filter (fun r => r.id ≥ 6726)).size == 139
#guard (uniqueInrOracleRulings.filter (fun r => r.id ≥ 6865)).size == 364
#guard (uniqueJ25OracleRulings.filter (fun r => r.id ≥ 7229)).size == 645
#guard (uniqueFdnOracleRulings.filter (fun r => r.id ≥ 7874)).size == 368
#guard (uniqueFdcOracleRulings.filter (fun r => r.id ≥ 8242)).size == 181
#guard (uniqueMb2OracleRulings.filter (fun r => r.id ≥ 8423)).size == 285
#guard (uniqueEb2OracleRulings.filter (fun r => r.sets.all (· == "eb2"))).size == 0
#guard (uniqueDskOracleRulings.filter (fun r => r.id ≥ 8708)).size == 220
#guard (uniqueDscOracleRulings.filter (fun r => r.id ≥ 8928)).size == 307
#guard (uniqueBlbOracleRulings.filter (fun r => r.id ≥ 9235)).size == 263
#guard (uniqueBlcOracleRulings.filter (fun r => r.id ≥ 9498)).size == 171
#guard (uniqueAcrOracleRulings.filter (fun r => r.id ≥ 9669)).size == 133
#guard (uniqueM3cOracleRulings.filter (fun r => r.id ≥ 9802)).size == 277
#guard (uniqueMh3OracleRulings.filter (fun r => r.id ≥ 10079)).size == 417
#guard (uniqueOtjOracleRulings.filter (fun r => r.id ≥ 10496)).size == 279
#guard (uniqueOtpOracleRulings.filter (fun r => r.id ≥ 10775)).size == 90
#guard (uniqueOtcOracleRulings.filter (fun r => r.id ≥ 10865)).size == 238
#guard (uniqueBigOracleRulings.filter (fun r => r.id ≥ 11103)).size == 49
#guard (uniquePipOracleRulings.filter (fun r => r.id ≥ 11152)).size == 284
#guard (uniqueMkmOracleRulings.filter (fun r => r.id ≥ 11436)).size == 237
#guard (uniqueCluOracleRulings.filter (fun r => r.id ≥ 11673)).size == 180
#guard (uniqueMkcOracleRulings.filter (fun r => r.id ≥ 11853)).size == 211
#guard (uniqueRvrOracleRulings.filter (fun r => r.id ≥ 12064)).size == 215
#guard (uniqueLccOracleRulings.filter (fun r => r.id ≥ 12279)).size == 273
#guard (uniqueLciOracleRulings.filter (fun r => r.id ≥ 12552)).size == 247
#guard (uniqueRexOracleRulings.filter (fun r => r.id ≥ 12799)).size == 25
#guard (uniqueLtrOracleRulings.filter (fun r => r.id ≥ 12824)).size == 204
#guard (uniqueLtcOracleRulings.filter (fun r => r.id ≥ 13028)).size == 246
#guard (uniqueWhoOracleRulings.filter (fun r => r.id ≥ 13274)).size == 229
#guard (uniqueWoeOracleRulings.filter (fun r => r.id ≥ 13503)).size == 202
#guard (uniqueWocOracleRulings.filter (fun r => r.id ≥ 13705)).size == 98
#guard (uniqueWotOracleRulings.filter (fun r => r.id ≥ 13803)).size == 55
#guard (uniqueCmmOracleRulings.filter (fun r => r.id ≥ 13858)).size == 508
#guard (uniqueMatOracleRulings.filter (fun r => r.id ≥ 14366)).size == 93
#guard (uniqueMocOracleRulings.filter (fun r => r.id ≥ 14459)).size == 289
#guard (uniqueMulOracleRulings.filter (fun r => r.id ≥ 14748)).size == 106
#guard (uniqueMomOracleRulings.filter (fun r => r.id ≥ 14854)).size == 262
#guard (uniqueSisOracleRulings.filter (fun r => r.id ≥ 15116)).size == 44
#guard (uniqueSirOracleRulings.filter (fun r => r.id ≥ 15160)).size == 138
#guard (uniqueOneOracleRulings.filter (fun r => r.id ≥ 15298)).size == 138
#guard (uniqueOncOracleRulings.filter (fun r => r.id ≥ 15436)).size == 51
#guard (uniqueDmrOracleRulings.filter (fun r => r.id ≥ 15487)).size == 157
#guard (uniqueJ22OracleRulings.filter (fun r => r.id ≥ 15644)).size == 465
#guard (uniqueBroOracleRulings.filter (fun r => r.id ≥ 16109)).size == 144
#guard (uniqueBrrOracleRulings.filter (fun r => r.id ≥ 16253)).size == 57
#guard (uniqueBrcOracleRulings.filter (fun r => r.id ≥ 16310)).size == 86
#guard (uniqueBotOracleRulings.filter (fun r => r.id ≥ 16396)).size == 43

end Mtg.Engine.Tests.OracleDataGuards

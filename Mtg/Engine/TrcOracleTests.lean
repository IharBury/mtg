import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.OracleData

/-!
# Star Trek Commander (TRC) Oracle rulings catalog & table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Commander* (TRC) is recorded in `uniqueOracleRulings`, every card named by a
TRC ruling exists in `starTrekCommanderCards`, and every TRC card is fully
parsed with no modelling errors.

Runtime gameplay checks for TRC rulings live in `Mtg.Engine.TrcOracleTests2`
and `Mtg.Engine.Tests.StarTrekCommander`.
-/

namespace Mtg.Engine.TrcRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def trcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

/-- The TRC card a Gatherer ruling name refers to. -/
def trcCardNamed? (name : String) : Option CardDef :=
  starTrekCommanderCards.find? (·.name == name)

#guard uniqueOracleRulingCount == 1694
#guard uniqueTrcOracleRulingCount == 467
#guard uniqueTrcOracleRulings.all (fun r => (trcRuling r.id).id == r.id)
#guard uniqueTrcOracleRulings.all (fun r => r.sets.any (· == "trc"))

/- Every TRC ruling names at least one card in this set. -/
#guard uniqueTrcOracleRulings.all (fun r =>
  r.cards.any (fun n => (trcCardNamed? n).isSome))

/- A comment that applies only to TRC names only TRC cards. -/
#guard uniqueTrcOracleRulings.all (fun r =>
  if r.sets.all (· == "trc") then r.cards.all (fun n => (trcCardNamed? n).isSome)
  else true)

/- Official Gatherer has rulings on 214 unique TRC cards (829 unique
(ruling, TRC card) associations across 467 distinct ruling comments). -/
#guard
  ((uniqueTrcOracleRulings.foldl (fun acc r => acc ++ r.cards.toList) []).filter
    (fun n => (trcCardNamed? n).isSome)).eraseDups.length == 214

#guard
  (uniqueTrcOracleRulings.foldl
    (fun acc r => acc + (r.cards.filter (fun n => (trcCardNamed? n).isSome)).size) 0) == 829

/- Every TRC card is fully parsed with no modelling errors (all abilities are structured). -/
#guard starTrekCommanderCards.all (fun c => c.modellingError?.isNone)
#guard starTrekCommanderCards.size == 351

end Mtg.Engine.TrcRulingTests

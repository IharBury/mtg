import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.RealityFractureFixtures
import Mtg.Engine.Tests.StarTrekFixtures
import Mtg.Engine.Tests.StarTrekCommanderFixtures
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Engine.Tests.ParseOracleSuites
import Mtg.Engine.Tests.EngineFeatureSuitesA
import Mtg.Engine.Tests.EngineFeatureSuitesB
import Mtg.Engine.Tests.EffectSuitesA
import Mtg.Engine.Tests.EffectSuitesB
import Mtg.Engine.Tests.MechanicSuites01
import Mtg.Engine.Tests.MechanicSuites02
import Mtg.Engine.Tests.MechanicSuites03
import Mtg.Engine.Tests.MechanicSuites04
import Mtg.Engine.Tests.MechanicSuites05
import Mtg.Engine.Tests.MechanicSuites06
import Mtg.Engine.Tests.MechanicSuites07
import Mtg.Engine.Tests.MechanicSuites08
import Mtg.Engine.Tests.MechanicSuites09
import Mtg.Engine.Tests.MechanicSuites10
import Mtg.Engine.Tests.SetSuitesRetro
import Mtg.Engine.Tests.SetSuites2025
import Mtg.Engine.Tests.SetSuitesFoundations
import Mtg.Engine.Tests.SetSuitesModern
import Mtg.Engine.Tests.SetSuitesUniverses
import Mtg.Engine.Tests.MysteryBooster2Eternal
import Mtg.Engine.Tests.Duskmourn
import Mtg.Engine.Tests.DuskmournCommander
import Mtg.Engine.Tests.Bloomburrow
import Mtg.Engine.Tests.BloomburrowCommander
import Mtg.Engine.Tests.AssassinsCreed
import Mtg.Engine.Tests.ModernHorizons3Commander
import Mtg.Engine.Tests.ModernHorizons3
import Mtg.Engine.Tests.OutlawsOfThunderJunction
import Mtg.Engine.Tests.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Tests.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Tests.OutlawsOfThunderJunctionTheBigScore
import Mtg.Engine.Tests.Fallout
import Mtg.Engine.Tests.MurdersAtKarlovManor
import Mtg.Engine.Tests.RavnicaClueEdition
import Mtg.Engine.Tests.MurdersAtKarlovManorCommander
import Mtg.Engine.Tests.RavnicaRemastered
import Mtg.Engine.Tests.LostCavernsOfIxalanCommander
import Mtg.Engine.Tests.LostCavernsOfIxalan
import Mtg.Engine.Tests.JurassicWorldCollection
import Mtg.Engine.Tests.LordOfTheRingsTalesOfMiddleEarth
import Mtg.Engine.Tests.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Tests.DoctorWho
import Mtg.Engine.Tests.WildsOfEldraine
import Mtg.Engine.Tests.WildsOfEldraineCommander
import Mtg.Engine.Tests.WildsOfEldraineEnchantingTales
import Mtg.Engine.Tests.CommanderMasters
import Mtg.Engine.Tests.Scavenge
import Mtg.Engine.Tests.Provoke
import Mtg.Engine.Tests.Fateseal
import Mtg.Engine.Tests.Surge
import Mtg.Engine.Tests.Prowl
import Mtg.Engine.Tests.Emerge
import Mtg.Engine.Tests.Escalate
import Mtg.Engine.Tests.Amplify
import Mtg.Engine.Tests.Buyback
import Mtg.Engine.Tests.TimeTravel
import Mtg.Engine.Tests.Descended
import Mtg.Engine.Tests.Convert
import Mtg.Engine.Tests.Recover
import Mtg.Engine.Tests.Fortify
import Mtg.Engine.Tests.UntapSymbol
import Mtg.Engine.Tests.ActivatedThisTurn
import Mtg.Engine.Tests.Learn
import Mtg.Engine.Tests.CounterLimit
import Mtg.Engine.Tests.Party
import Mtg.Engine.Tests.FaceDownReveal
import Mtg.Engine.Tests.InstantSorceryNoBf
import Mtg.Engine.Tests.Phasing
import Mtg.Engine.Tests.WorldRule
import Mtg.Engine.Tests.Haunt
import Mtg.Engine.Tests.AuraSwap
import Mtg.Engine.Tests.OwnerZone

/-!
# Engine Test Fixtures

Re-exports the `Mtg.Engine.Tests.*` fixture and rule modules without pulling in
the sharded `Mtg.Engine.Tests.Events` suite, allowing `MtgDemo` checks to
elaborate in parallel with `Mtg.Engine.Tests.Events.*`.
-/

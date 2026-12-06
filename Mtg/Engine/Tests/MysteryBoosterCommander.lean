import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Mystery Booster Commander Edition (MBC)

Runtime gameplay and deck-validation tests for MBC set mechanics and all 9
unruled MBC cards:
- Rulebreaker Commander deck validation (`validateCommanderDeck` across all 8
  Rulebreaker commanders: `Seluma`, `Tolabow`, `The Unluckiest Planeswalker`,
  `Maular`, `Grizzlegom`, `Whtz`, `The Everforger`, `Valko Indorian`)
- Unruled MBC cards: `Dyfed, the Guiding Hand` (Powerstone tokens + untap + tutor),
  `Boss Uramon, Shadow's Reach` (shadow + attacking Rogue deathtouch + Rat Rogue token),
  `Blor the Impervious`, `Davvol, Evincar of Rath`, `Nephilim Epochal` (tutor + pump +
  monocolored evasion), `The Weaver King` (shadow + mill + reanimate milled creature),
  `Zagorka, Mother of Sanctum` (Sanctum land token + can't attack you next turn),
  `Mind Stone`, and `Thought Vessel`
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcFillBasic (land : CardDef) (n : Nat) : Array CardDef :=
  Array.replicate n land

/-! ### 1. Rulebreaker Commander deck validation (CR 903.5 + Rulebreaker) -/

#guard
  let blackAngel := fromOracle ["Fallen Angel", "{3}{B}{B}", "Creature — Angel", "3/3", "Flying"]
  let blackBear := fromOracle ["Black Bear", "{1}{B}", "Creature — Bear", "2/2"]
  let redAura := fromOracle ["Fire Aura", "{R}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +1/+0."]
  let blueSeven := fromOracle ["Sea Leviathan", "{5}{U}{U}", "Creature — Leviathan", "7/7"]
  let blueSix := fromOracle ["Sea Serpent", "{4}{U}{U}", "Creature — Serpent", "6/6"]
  let greenX := fromOracle ["Hydra X", "{X}{G}", "Creature — Hydra", "0/0"]
  let blueInstant := fromOracle ["Opt Test", "{U}", "Instant", "Draw a card."]
  let redInstant := fromOracle ["Flame Test", "{R}", "Instant", "Flame Test deals 1 damage to any target."]
  let whiteArtifactCreature := fromOracle ["White Bot", "{2}{W}", "Artifact Creature — Construct", "2/2"]
  let greenPhyrexian := fromOracle ["Phyrexian Scout", "{1}{G}", "Creature — Phyrexian Scout", "2/2"]
  -- Seluma allows off-color Angel + off-color basic Swamp, but rejects off-color Bear, duplicate Angels, and wrong size.
  let selumaOk := (validateCommanderDeck #[selumaLightOfAysen] (#[blackAngel, swamp] ++ mbcFillBasic plains 97)).isOk
  let selumaNoBear := match validateCommanderDeck #[selumaLightOfAysen] (#[blackBear] ++ mbcFillBasic plains 98) with
    | .error (.invalidColorIdentity "Black Bear") => true | _ => false
  let selumaNoDup := match validateCommanderDeck #[selumaLightOfAysen] (#[blackAngel, blackAngel] ++ mbcFillBasic plains 97) with
    | .error (.duplicateCard "Fallen Angel" 2) => true | _ => false
  let selumaNo101 := match validateCommanderDeck #[selumaLightOfAysen] (mbcFillBasic plains 100) with
    | .error (.wrongDeckSize 101 100 false) => true | _ => false
  -- Rulebreaker only applies when designated as commander, not in the 99!
  let nonCmdNoRb := (validateCommanderDeck #[blorTheImpervious] (#[selumaLightOfAysen, blackAngel] ++ mbcFillBasic forest 97)).isOk == false
  -- Tolabow: chosen extra color (green) lets green instants/sorceries + any basic lands in, rejects red instant.
  let tolabowGreen := (validateCommanderDeck #[tolabowLochRascal] (#[giantGrowth, forest] ++ mbcFillBasic island 97) (extraColor? := some .green)).isOk
  let tolabowNoRed := !(validateCommanderDeck #[tolabowLochRascal] (#[redInstant] ++ mbcFillBasic island 98) (extraColor? := some .green)).isOk
  let tolabowNoBlueExtra := match validateCommanderDeck #[tolabowLochRascal] (mbcFillBasic island 99) (extraColor? := some .blue) with
    | .error (.invalidExtraColorChoice .blue) => true | _ => false
  -- The Unluckiest Planeswalker: any Aura + any basic lands.
  let unluckiestOk := (validateCommanderDeck #[theUnluckiestPlaneswalker] (#[redAura, blueInstant] ++ mbcFillBasic mountain 97)).isOk == false &&
    (validateCommanderDeck #[theUnluckiestPlaneswalker] (#[fromOracle ["Blue Aura", "{U}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +0/+1."], island] ++ mbcFillBasic mountain 97)).isOk
  -- Maular: creature with MV >= 7 of any color allowed, MV 6 rejected, X=0 so {X}{G} creature has MV 1.
  let maularOk := (validateCommanderDeck #[maularTheNextEvolution] (#[blueSeven, island] ++ mbcFillBasic forest 97)).isOk &&
    !(validateCommanderDeck #[maularTheNextEvolution] (#[blueSix] ++ mbcFillBasic forest 98)).isOk &&
    (validateCommanderDeck #[maularTheNextEvolution] (#[greenX] ++ mbcFillBasic forest 98)).isOk
  -- Grizzlegom: any land cards (including Swamp/Island/Plains).
  let grizzlegomOk := (validateCommanderDeck #[grizzlegomHurloonHero] (#[plains, island, swamp] ++ mbcFillBasic forest 96)).isOk
  -- Whtz: no maximum deck size (200+ legal), still minimum 100.
  let whtzOk := (validateCommanderDeck #[whtzTheBibliophile] (mbcFillBasic island 200)).isOk &&
    !(validateCommanderDeck #[whtzTheBibliophile] (mbcFillBasic island 98)).isOk
  -- The Everforger: artifact creature and Equipment of any color identity.
  let everforgerOk := (validateCommanderDeck #[theEverforger] (#[whiteArtifactCreature, plains] ++ mbcFillBasic island 97)).isOk &&
    !(validateCommanderDeck #[theEverforger] (#[blackBear] ++ mbcFillBasic island 98)).isOk
  -- Valko Indorian: Phyrexian cards of any color identity (creature type Phyrexian, not non-Phyrexian).
  let valkoOk := (validateCommanderDeck #[valkoIndorian] (#[greenPhyrexian, forest] ++ mbcFillBasic swamp 97)).isOk &&
    !(validateCommanderDeck #[valkoIndorian] (#[grizzlyBears] ++ mbcFillBasic swamp 98)).isOk
  selumaOk && selumaNoBear && selumaNoDup && selumaNo101 && nonCmdNoRb &&
    tolabowGreen && tolabowNoRed && tolabowNoBlueExtra &&
    unluckiestOk && maularOk && grizzlegomOk && whtzOk && everforgerOk && valkoOk

/-! ### 2. Unruled MBC cards -/

/- `Dyfed, the Guiding Hand`: +1 creates two tapped Powerstone tokens whose `{C}`
can't be spent to cast a nonartifact spell, can be spent on an artifact spell;
-X untaps X target artifacts; -6 searches library for an artifact onto battlefield. -/
#guard
  let g0 := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let dyf := namedPermanent g0 "Dyfed, the Guiding Hand"
  -- +1 creates two tapped Powerstone tokens
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate dyf.id 0))
  let pstones := (g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .powerstone)
  let twoTapped := pstones.size == 2 && pstones.all (·.status.tapped)
  -- Untap one Powerstone and verify mana spending restriction: artifact OK, nonartifact blocked.
  let ps0 := pstones[0]!
  let g2 := g1.untapPermanent ps0
  let g2 := mustApply g2 ⟨0⟩ (.tapForMana ps0.id .colorless)
  let nonArtSpell := fromOracle ["One-Mana Sorcery", "{1}", "Sorcery", "Draw a card."]
  let artSpell := fromOracle ["One-Mana Relic", "{1}", "Artifact"]
  let gNonArt := addToHand g2 nonArtSpell ⟨0⟩
  let gNonArt := mustApply gNonArt ⟨0⟩ (.cast (handCardNamed gNonArt ⟨0⟩ "One-Mana Sorcery").id)
  let nonArtRejected := (gNonArt.apply ⟨0⟩ .pay).isOk == false ||
    ((gNonArt.apply ⟨0⟩ .pay).toOption.any (fun g' => g'.stack.isEmpty))
  let gArt := addToHand g2 artSpell ⟨0⟩
  let gArt := mustApply gArt ⟨0⟩ (.cast (handCardNamed gArt ⟨0⟩ "One-Mana Relic").id)
  let gArt := passBoth (mustApply gArt ⟨0⟩ .pay)
  let artCastOk := onBattlefield gArt "One-Mana Relic"
  -- -X (X = 1) untaps a tapped artifact
  let gU := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let gU := addPermanent gU mindStone ⟨0⟩ ⟨0⟩
  let ms := namedPermanent gU "Mind Stone"
  let gU := gU.becomeTapped ms
  let gU := mustApply gU ⟨0⟩ (.activate (namedPermanent gU "Dyfed, the Guiding Hand").id 1)
  let gU := mustApply gU ⟨0⟩ (.chooseX 1)
  let gU := mustApply gU ⟨0⟩ (.target (.permanent ms.id))
  let gU := passBoth gU
  let untapOk := !(namedPermanent gU "Mind Stone").status.tapped
  -- -6 searches library for an artifact card onto the battlefield
  let gS := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let gS := gS.recordPutCounters (namedPermanent gS "Dyfed, the Guiding Hand").id .loyalty 2 (byPlayer := some ⟨0⟩)
  let gS := addToLibraryTop gS thoughtVessel ⟨0⟩
  let gS := passBoth (mustApply gS ⟨0⟩ (.activate (namedPermanent gS "Dyfed, the Guiding Hand").id 2))
  let tv := (gS.objects.find? (·.name == "Thought Vessel")).get!
  let gS := mustApply gS ⟨0⟩ (.choosePermanents #[tv.id])
  let searchOk := onBattlefield gS "Thought Vessel"
  twoTapped && nonArtRejected && artCastOk && untapOk && searchOk

/- `Boss Uramon, Shadow's Reach`: has shadow (can't be blocked by non-shadow),
grants attacking Rogues deathtouch, and creates a 1/1 black Rat Rogue token on
combat damage to a player. -/
#guard
  let g := addPermanent mbcMain bossUramonShadowsReach ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let ur := namedPermanent g "Boss Uramon, Shadow's Reach"
  let bear := namedPermanent g "Grizzly Bears"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ur.id] (some ⟨1⟩))
  let attackingDeathtouch := g.hasDeathtouch (namedPermanent g "Boss Uramon, Shadow's Reach")
  let g := passBoth g -- into declareBlockers
  let bearCantBlock := (g.apply ⟨1⟩ (.declareBlockers #[(bear.id, ur.id)])).isOk == false
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- into combatDamage & resolve trigger
  let g := Idle.settle g 20
  let ratTokens := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g.hasSubtype o .rat && g.hasSubtype o .rogue)
  attackingDeathtouch && bearCantBlock && ratTokens.size == 1 && (g.player ⟨1⟩).life == 18

/- `Blor the Impervious`: 3/3 with trample, hexproof, and indestructible. -/
#guard
  let g := addPermanent mbcMain blorTheImpervious ⟨0⟩ ⟨0⟩
  let blor := namedPermanent g "Blor the Impervious"
  g.power blor == 3 && g.toughness blor == 3 &&
    g.hasTrample blor && g.hasHexproof blor && g.hasIndestructible blor

/- `Davvol, Evincar of Rath`: whenever another creature you control enters,
you lose 1 life and add `{B}`. -/
#guard
  let g := addPermanent mbcMain davvolEvincarOfRath ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 2
  let g := addToHand g grizzlyBears ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Grizzly Bears").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- Bears enters, Davvol triggers
  let g := passBoth g -- Davvol trigger resolves
  (g.player ⟨0⟩).life == 19 && (g.player ⟨0⟩).manaPool.get (.colored .black) == 1

/- `Nephilim Epochal`: ETB tutors a Nephilim into hand; other Nephilim pump
each other by +1/+1; can't be blocked by monocolored creatures (can be blocked
by multicolored creatures). -/
#guard
  let otherNephilim := fromOracle ["Test Nephilim", "{1}{W}{U}", "Creature — Nephilim", "2/2"]
  let multiBlocker := fromOracle ["Guild Guard", "{W}{U}", "Creature — Soldier", "2/2"]
  let g := addToLibraryTop mbcMain otherNephilim ⟨0⟩
  let g := withMana g ⟨0⟩ .white 4
  let g := withMana g ⟨0⟩ .blue 4
  let g := withMana g ⟨0⟩ .red 4
  let g := withMana g ⟨0⟩ .green 4
  let g := withMana g ⟨0⟩ .black 4
  let g := addToHand g nephilimEpochal ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Nephilim Epochal").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB trigger
  let g := passBoth g -- search library
  let nephCard := (g.objects.find? (·.name == "Test Nephilim")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[nephCard.id])
  let tutoredOk := inHand g ⟨0⟩ "Test Nephilim"
  -- Put second Nephilim on battlefield -> Nephilim Epochal becomes 5/5!
  let g := addPermanent g otherNephilim ⟨0⟩ ⟨0⟩
  let pumpedOk := g.power (namedPermanent g "Nephilim Epochal") == 5 &&
    g.toughness (namedPermanent g "Nephilim Epochal") == 5
  -- Monocolored Grizzly Bears can't block Nephilim Epochal, multicolored Guild Guard can.
  let gC := addPermanent mbcMain nephilimEpochal ⟨0⟩ ⟨0⟩
  let gC := addPermanent gC grizzlyBears ⟨1⟩ ⟨1⟩
  let gC := addPermanent gC multiBlocker ⟨1⟩ ⟨1⟩
  let ne := namedPermanent gC "Nephilim Epochal"
  let bear := namedPermanent gC "Grizzly Bears"
  let guard := namedPermanent gC "Guild Guard"
  let gC := skipToPending gC .declareAttackers 40
  let gC := mustApply gC ⟨0⟩ (.declareAttackers #[ne.id] (some ⟨1⟩))
  let gC := passBoth gC
  let monoBlocked := (gC.apply ⟨1⟩ (.declareBlockers #[(bear.id, ne.id)])).isOk
  let multiBlocked := (gC.apply ⟨1⟩ (.declareBlockers #[(guard.id, ne.id)])).isOk
  tutoredOk && pumpedOk && !monoBlocked && multiBlocked

/- `The Weaver King`: deals 3 combat damage -> opponent mills 3 cards, then
puts a creature card milled this turn from opponent's graveyard onto the
battlefield under your control. -/
#guard
  let g := addPermanent mbcMain theWeaverKing ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop g mountain ⟨1⟩) grizzlyBears ⟨1⟩) island ⟨1⟩
  let wk := namedPermanent g "The Weaver King"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[wk.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g
  let g := Idle.settle g 30
  (g.player ⟨1⟩).life == 17 && onBattlefield g "Grizzly Bears" &&
    g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨0⟩

/- `Zagorka, Mother of Sanctum`: at beginning of end step, each player may
create a tapped Sanctum land token; an opponent who does can't attack you
during their next turn. -/
#guard
  let g := addPermanent mbcMain zagorkaMotherOfSanctum ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := skipTo g .end 20
  let g := passBoth g -- Zagorka end-step trigger resolves
  -- Player 0 accepts Sanctum, Player 1 accepts Sanctum
  let g := mustApply g ⟨0⟩ .accept
  let g := mustApply g ⟨1⟩ .accept
  let g := Idle.settle g 10
  let p0Sanctum := (g.permanentsOf ⟨0⟩).any (fun o => o.name == "Sanctum" && o.status.tapped && g.isLand o)
  let p1Sanctum := (g.permanentsOf ⟨1⟩).any (fun o => o.name == "Sanctum" && o.status.tapped && g.isLand o)
  -- Advance to Player 1's declare attackers: Grizzly Bears cannot attack Player 0!
  let g := skipToPending g .declareAttackers 40
  let bear := namedPermanent g "Grizzly Bears"
  let p1Active := g.activePlayer == ⟨1⟩
  let cantAttack := (g.apply ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨0⟩))).isOk == false
  p0Sanctum && p1Sanctum && p1Active && cantAttack

/- `Mind Stone` and `Thought Vessel`: Mind Stone taps for `{C}` or sacrifices
to draw; Thought Vessel taps for `{C}` and removes maximum hand size. -/
#guard
  let g := addPermanent mbcMain mindStone ⟨0⟩ ⟨0⟩
  let g := addPermanent g thoughtVessel ⟨0⟩ ⟨0⟩
  let ms := namedPermanent g "Mind Stone"
  let tv := namedPermanent g "Thought Vessel"
  let g1 := mustApply g ⟨0⟩ (.tapForMana tv.id .colorless)
  let handBefore := handSize g1 ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.activate ms.id 1)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := passBoth g1
  !onBattlefield g1 "Mind Stone" && handSize g1 ⟨0⟩ == handBefore + 1 &&
    g.effectiveMaxHandSize ⟨0⟩ == none

end Mtg.Engine.Tests

import MumfordUpstream.CyclicPeriodCompactDeckAction
import OAI.AlgebraicGeometry.Betti.Scheme

/-! The algebraic scalar action induces genuine pullback on singular
cohomology of the complex points of the proper curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

def compactPeriodOver : Over (Spec (.of ℂ)) :=
  Over.mk (compactPeriodStructureMap b p hp)

def compactPeriodDeckOver (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) : compactPeriodOver b p hp ≅ compactPeriodOver b p hp :=
  Over.isoMk (compactPeriodDeck b p hp ζ hζ) (by
    change (compactPeriodDeck b p hp ζ hζ).hom ≫ compactPeriodStructureMap b p hp =
      compactPeriodStructureMap b p hp
    unfold compactPeriodStructureMap
    rw [← Category.assoc,compactPeriodDeck_over])

abbrev compactPeriodBettiH1 := schemeBetti (ModuleCat.of ℂ ℂ) (compactPeriodOver b p hp) 1

/-- Pullback by the native algebraic automorphism on the honest Betti
cohomology of the complex compact covering curve. -/
def compactPeriodBettiH1Deck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) : compactPeriodBettiH1 b p hp ≅ compactPeriodBettiH1 b p hp :=
  (schemeBettiFunctor (ModuleCat.of ℂ ℂ) 1).mapIso (compactPeriodDeckOver b p hp ζ hζ).op

theorem compactPeriodBettiH1Deck_hom (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (compactPeriodBettiH1Deck b p hp ζ hζ).hom =
      schemeBettiMap (ModuleCat.of ℂ ℂ) 1 (compactPeriodDeckOver b p hp ζ hζ).hom := rfl

theorem compactPeriodBettiH1Deck_one : compactPeriodBettiH1Deck b p hp 1 (one_pow _) = Iso.refl _ := by
  apply Iso.ext
  rw [compactPeriodBettiH1Deck_hom,← schemeBettiFunctor_map]
  have h : (compactPeriodDeckOver b p hp 1 (one_pow _)).hom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change (compactPeriodDeck b p hp 1 (one_pow _)).hom = (Iso.refl (compactPeriodCurve b p hp)).hom
    rw [compactPeriodDeck_one]
  rw [h]
  exact (schemeBettiFunctor (ModuleCat.of ℂ ℂ) 1).map_id _

theorem compactPeriodBettiH1Deck_trans (ζ ω : ℂ) (hζ : ζ^b.coverDegree = 1) (hω : ω^b.coverDegree = 1) :
    (compactPeriodBettiH1Deck b p hp ζ hζ).trans (compactPeriodBettiH1Deck b p hp ω hω) =
      compactPeriodBettiH1Deck b p hp (ζ*ω) (by rw [mul_pow,hζ,hω,one_mul]) := by
  apply Iso.ext
  change (compactPeriodBettiH1Deck b p hp ζ hζ).hom ≫ (compactPeriodBettiH1Deck b p hp ω hω).hom = _
  simp only [compactPeriodBettiH1Deck_hom,← schemeBettiFunctor_map,← Functor.map_comp]
  congr 1
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  change ((compactPeriodDeck b p hp ω hω).trans (compactPeriodDeck b p hp ζ hζ)).hom =
    (compactPeriodDeck b p hp (ζ*ω) _).hom
  have h := compactPeriodDeck_trans b p hp ω ζ hω hζ
  simpa only [mul_comm] using congrArg Iso.hom h

/-- The cyclic root group acts on native degree-one singular cohomology
by pullback along the algebraic deck maps. -/
def compactPeriodBettiH1DeckAction : rootsOfUnity b.coverDegree ℂ →* Aut (compactPeriodBettiH1 b p hp) where
  toFun ζ := Aut.of (compactPeriodBettiH1Deck b p hp ((ζ : ℂˣ) : ℂ) ((mem_rootsOfUnity' _ _).mp ζ.property))
  map_one' := congrArg Aut.of (compactPeriodBettiH1Deck_one b p hp)
  map_mul' ζ ω := by
    apply Aut.ext
    change compactPeriodBettiH1Deck b p hp (((ζ*ω : rootsOfUnity b.coverDegree ℂ) : ℂˣ) : ℂ) _ =
      (compactPeriodBettiH1Deck b p hp ((ω : ℂˣ) : ℂ) _).trans
        (compactPeriodBettiH1Deck b p hp ((ζ : ℂˣ) : ℂ) _)
    have h := compactPeriodBettiH1Deck_trans b p hp ((ω : ℂˣ) : ℂ) ((ζ : ℂˣ) : ℂ)
      ((mem_rootsOfUnity' _ _).mp ω.property) ((mem_rootsOfUnity' _ _).mp ζ.property)
    simpa only [Subgroup.coe_mul,Units.val_mul,mul_comm] using h.symm

#print axioms compactPeriodBettiH1Deck_hom
#print axioms compactPeriodBettiH1DeckAction

end

end MumfordUpstream.CyclicPeriodCompactCurve

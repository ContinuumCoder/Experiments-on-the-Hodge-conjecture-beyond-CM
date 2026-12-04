import MumfordUpstream.CyclicPeriodBettiRestriction
import MumfordUpstream.CyclicPeriodUnbranchedPointDeck

/-! Restriction of compact Betti cohomology to the analytic cover used
by the actual path integrals commutes with the exact scalar rotation. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.Functor

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

abbrev unbranchedPeriodSpace := TopCat.of (unbranchedCover b p)

def unbranchedPeriodRotate (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    unbranchedPeriodSpace b p ⟶ unbranchedPeriodSpace b p :=
  TopCat.ofHom ⟨rotateCoverPoint b p ζ hζ,
    (continuous_subtype_val.fst.prodMk (continuous_const.mul continuous_subtype_val.snd)).subtype_mk _⟩

def unbranchedPeriodInclusion : unbranchedPeriodSpace b p ⟶ schemePointSpace (compactPeriodOver b p hp) :=
  (TopCat.isoOfHomeo (unbranchedCoverSchemeHomeomorph b p)).inv ≫
    schemeComplexPointsFunctor.map (compactPeriodUnbranchedOver b p hp)

theorem unbranchedPeriodInclusion_deck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    unbranchedPeriodInclusion b p hp ≫ schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom =
      unbranchedPeriodRotate b p ζ hζ ≫ unbranchedPeriodInclusion b p hp := by
  apply TopCat.ext
  intro z
  let H := unbranchedCoverSchemeHomeomorph b p
  let i := compactPeriodUnbranchedOver b p hp
  let D := (compactPeriodDeckOver b p hp ζ hζ).hom
  let d := unbranchedDeckOver b p ζ hζ
  let R := rotateCoverPoint b p ζ hζ
  have hLocal : schemeComplexPoints.map d (H.symm z) = H.symm (R z) := by
    apply H.injective
    have h := unbranchedSchemePoint_deck b p ζ hζ (H.symm z)
    change H (schemeComplexPoints.map d (H.symm z)) = R (H (H.symm z)) at h
    simpa only [H.apply_symm_apply] using h
  change schemeComplexPoints.map D (schemeComplexPoints.map i (H.symm z)) =
    schemeComplexPoints.map i (H.symm (R z))
  rw [← schemeComplexPoints.map_comp,compactPeriodDeckOver_restricts_unbranched b p hp ζ hζ,
    schemeComplexPoints.map_comp,hLocal]

def compactPeriodBettiH1RestrictAnalytic :
    compactPeriodBettiH1 b p hp ⟶
      OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCohomology
        (ModuleCat.of ℂ ℂ) (unbranchedPeriodSpace b p) 1 :=
  singularCohomologyPullback (ModuleCat.of ℂ ℂ) (unbranchedPeriodInclusion b p hp) 1

/-- Compact H¹ restricts equivariantly to the very topological space on
which the period words and their moving integrals were constructed. -/
theorem compactPeriodBettiH1Deck_restricts_analytic (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (compactPeriodBettiH1Deck b p hp ζ hζ).hom ≫ compactPeriodBettiH1RestrictAnalytic b p hp =
      compactPeriodBettiH1RestrictAnalytic b p hp ≫
        singularCohomologyPullback (ModuleCat.of ℂ ℂ) (unbranchedPeriodRotate b p ζ hζ) 1 := by
  rw [compactPeriodBettiH1Deck_hom]
  unfold compactPeriodBettiH1RestrictAnalytic schemeBettiMap
  rw [← singularCohomologyPullback_comp,← singularCohomologyPullback_comp,unbranchedPeriodInclusion_deck]

#print axioms unbranchedPeriodInclusion_deck
#print axioms compactPeriodBettiH1Deck_restricts_analytic

end

end MumfordUpstream.CyclicPeriodCompactCurve

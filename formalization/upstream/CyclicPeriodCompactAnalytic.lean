import MumfordUpstream.CyclicPeriodUnbranchedScheme
import MumfordUpstream.CyclicPeriodCompactBettiDeck
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion

/-! The actual complex-point open of the proper Kummer normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ)

abbrev unbranchedCoverOver : Over Foundations.Scheme.ProjectiveSpace.complexBase :=
  Foundations.Scheme.AffineComplexPoints.affineSchemeOver ℂ (UnbranchedCoverRing b p)

def compactPeriodUnbranchedOpenOver (hp : Function.Injective p) :
    unbranchedCoverOver b p ⟶ compactPeriodOver b p hp :=
  Over.homMk (compactPeriodUnbranchedOpen b p hp) (compactPeriodUnbranchedOpen_over_base b p hp)

instance compactPeriodUnbranchedOpenOver_isOpenImmersion (hp : Function.Injective p) :
    IsOpenImmersion (compactPeriodUnbranchedOpenOver b p hp).left :=
  compactPeriodUnbranchedOpen_isOpenImmersion b p hp

/-- The complex points whose parameter lies in the finite chart away from
the eight branch points. -/
def compactPeriodUnbranchedPointSet (hp : Function.Injective p) :
    Set (schemeComplexPoints (compactPeriodOver b p hp)) :=
  (compactPeriodProjection b p hp ∘ schemeComplexPoints.underlying) ⁻¹'
    ((ProjectiveLine.chartMap ℂ false) ''
      (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])))

theorem compactPeriodUnbranchedPointMap_range (hp : Function.Injective p) :
    Set.range (schemeComplexPoints.map (compactPeriodUnbranchedOpenOver b p hp)) =
      compactPeriodUnbranchedPointSet b p hp := by
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  exact congrArg (fun S : Set (compactPeriodCurve b p hp) =>
    (@schemeComplexPoints.underlying (compactPeriodOver b p hp)) ⁻¹' S)
    (compactPeriodUnbranchedOpen_range b p hp)

/-- The native analytic topology on the affine algebra is the induced
topology of this open subset of the proper normalization. -/
def compactPeriodUnbranchedPointHomeomorph (hp : Function.Injective p) :
    schemeComplexPoints (unbranchedCoverOver b p) ≃ₜ (compactPeriodUnbranchedPointSet b p hp) :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion
    (compactPeriodUnbranchedOpenOver b p hp)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (compactPeriodUnbranchedPointMap_range b p hp))

theorem compactPeriodUnbranchedPointHomeomorph_val (hp : Function.Injective p)
    (q : schemeComplexPoints (unbranchedCoverOver b p)) :
    (compactPeriodUnbranchedPointHomeomorph b p hp q).val =
      schemeComplexPoints.map (compactPeriodUnbranchedOpenOver b p hp) q := rfl

theorem compactPeriodUnbranchedPointSet_isOpen (hp : Function.Injective p) :
    IsOpen (compactPeriodUnbranchedPointSet b p hp) := by
  rw [← compactPeriodUnbranchedPointMap_range]
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion
    (compactPeriodUnbranchedOpenOver b p hp)).isOpen_range

#print axioms compactPeriodUnbranchedPointHomeomorph
#print axioms compactPeriodUnbranchedPointSet_isOpen

end

end MumfordUpstream.CyclicPeriodCompactCurve

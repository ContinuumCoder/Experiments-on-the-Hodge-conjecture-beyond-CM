import MumfordUpstream.CyclicPeriodBettiRestriction
import MumfordUpstream.CyclicPeriodCompactPaths

/-! Points of the compact branch chart under the actual algebraic deck map. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private theorem affineDeck_pointCoordinates (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (χ : affineComplexPoints (UnbranchedCoverRing b p)) :
    (unbranchedCoverAffineHomeomorph b p
      (χ.comp ((unbranchedDeck b p ζ hζ).restrictScalars ℂ))).val =
      ((unbranchedCoverAffineHomeomorph b p χ).val.1,
        ζ * (unbranchedCoverAffineHomeomorph b p χ).val.2) := by
  rw [unbranchedCoverAffineHomeomorph_coordinates, unbranchedCoverAffineHomeomorph_coordinates]
  apply Prod.ext
  · change χ (unbranchedDeck b p ζ hζ (algebraMap (UnbranchedBaseRing b p)
        (UnbranchedCoverRing b p) (algebraMap ℂ[X] (UnbranchedBaseRing b p) X))) = _
    rw [(unbranchedDeck b p ζ hζ).commutes]
    rfl
  · change χ (unbranchedDeck b p ζ hζ (unbranchedCoveringCoordinate b p)) =
      ζ * χ (unbranchedCoveringCoordinate b p)
    rw [unbranchedDeck_root, map_mul, χ.commutes]
    rfl

/-- Under the concrete unbranched coordinate chart, the compact deck
map fixes the base coordinate and multiplies the covering root by the
same scalar that defines the action on the affine algebra. -/
theorem compactPeriodDeck_openPoint (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (x : unbranchedCover b p) :
    ∃ y : unbranchedCover b p, y.val = (x.val.1,ζ*x.val.2) ∧
      schemeComplexPoints.map (compactPeriodDeckOver b p hp ζ hζ).hom
        (compactPeriodPathInclusion b p hp x) = compactPeriodPathInclusion b p hp y := by
  obtain ⟨χ,rfl⟩ := (unbranchedCoverAffineHomeomorph b p).surjective x
  let f := (unbranchedDeck b p ζ hζ).restrictScalars ℂ
  let y := unbranchedCoverAffineHomeomorph b p (χ.comp f)
  refine ⟨y,affineDeck_pointCoordinates b p ζ hζ χ,?_⟩
  rw [compactPeriodPathInclusion_eq_pointMap, compactPeriodPathInclusion_eq_pointMap]
  have hcompat (a : affineComplexPoints (UnbranchedCoverRing b p)) :
      (unbranchedCoverSchemeHomeomorph b p).symm (unbranchedCoverAffineHomeomorph b p a) =
        affineSchemePointEquiv _ a := by
    unfold unbranchedCoverSchemeHomeomorph
    simp
    rfl
  rw [hcompat, hcompat]
  change (affineSchemePointEquiv _ χ ≫ compactPeriodUnbranchedOpenOver b p hp) ≫
    (compactPeriodDeckOver b p hp ζ hζ).hom =
    affineSchemePointEquiv _ (χ.comp f) ≫ compactPeriodUnbranchedOpenOver b p hp
  rw [Category.assoc, compactPeriodDeckOver_restricts_unbranched, ← Category.assoc]
  congr 1
  exact (affineSchemePointEquiv_comap f χ).symm

#print axioms compactPeriodDeck_openPoint

end
end MumfordUpstream.CyclicPeriodCompactCurve

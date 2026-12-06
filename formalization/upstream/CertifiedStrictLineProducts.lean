import MumfordUpstream.CertifiedStrictLineBoundary
import MumfordUpstream.NativeProperMarkedLineProducts
import MumfordUpstream.RelativeProjectiveLineEmbedding
import MumfordUpstream.PolynomialLineCharacter

/-! The proper corrected cubic family over the actual branch line admits marked local products. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient MumfordUpstream.RelativeBoundaryCoordinates
open MumfordUpstream.StratifiedProductFiber
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "R" => CertifiedFrameRing
private abbrev A := framedCoefficients.map frameToCertified
private abbrev e := certifiedRelativeFrameEquiv
private abbrev p := certifiedRelativeCenter
private abbrev he := certifiedRelativeFrameEquiv_origin

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (C₀ : RelativeClosedCubic A) (d : Polynomial ℂ) (α : R →ₐ[ℂ] Localization.Away d)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev X := strictTransformScheme (M D hD).toBase C₀.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure e p he D hD A C₀
private abbrev V := relativeCubicStrictRegularOpen e p he D hD A C₀
private abbrev W := relativeLineFamily d (f D hD C₀) α
private abbrev q := relativeLineFamilyProjection d (f D hD C₀) α
private abbrev U := pullback.fst (f D hD C₀) (Spec.map (CommRingCat.ofHom α.toRingHom)) ⁻¹ᵁ V D hD C₀

/-- The fixed projective presentation gives actual marked local products
with the same ample class on every fibre of the chosen parameter window. -/
theorem exists_certifiedStrictLineProduct
    [IsIntegral (W D hD C₀ d α).left] [Smooth (W D hD C₀ d α).hom] [IsSeparated (W D hD C₀ d α).hom]
    [Smooth (q D hD C₀ d α).left]
    (hChart : CertifiedStrictBoundaryCharts C₀ D hD)
    (hEval : ∀ t : ℂ, ∀ ht : d.eval t ≠ 0,
      ∃ a : CertifiedCubicPlaneParameter, (polynomialOpenEvalComplex d t ht).comp α = certifiedFrameEvalAlg a)
    (n : ℕ) (i : X D hD C₀ ⟶ pullback (projectiveSpaceToBase n) (affineSchemeOver ℂ R).hom)
    [IsClosedImmersion i] (hi : i ≫ pullback.snd _ _ = f D hD C₀) (s : ℂ) (hs : s ∈ principalLineWindow d) :
    ∃ T : Opens ℂ, s ∈ T ∧ T ≤ principalLineWindow d ∧ ContractibleSpace T ∧
      Nonempty (StratifiedProductChart (principalLinePointMap d (q D hD C₀ d α))
        (markedOpenPoints (U D hD C₀ d α)) s T) := by
  let P := Over.mk (projectiveSpaceToBase n)
  let B := affineSchemeOver ℂ (Localization.Away d)
  obtain ⟨j,hJ,hJb,_⟩ := relativeProjectiveLineEmbedding d (f D hD C₀) α n i hi
  let : IsClosedImmersion j.left := hJ
  let : CompactSpace (schemeComplexPoints P) :=
    OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveScheme.projectiveSchemeComplexPoints_compactSpace n
  let : T2Space (schemeComplexPoints B) := (gaussianPrincipalParameterHomeomorph d).isEmbedding.t2Space
  let : T2Space (schemeComplexPoints (productScheme P B)) := (productPointsHomeomorph P B).isEmbedding.t2Space
  let : T2Space (schemeComplexPoints (W D hD C₀ d α)) :=
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion j).isEmbedding.t2Space
  have hEval' (t : Localization.Away d →ₐ[ℂ] ℂ) :
      ∃ a : CertifiedCubicPlaneParameter, t.comp α = certifiedFrameEvalAlg a := by
    obtain ⟨z,hz,rfl⟩ := polynomialLineCharacter_eq d t
    exact hEval z hz
  exact exists_nativeMarkedLineProduct d (q D hD C₀ d α) j hJb _
    (certifiedStrictLine_hasNativeBoundaryCharts D hD C₀ d α hChart hEval') s hs

#print axioms exists_certifiedStrictLineProduct

end
end MumfordUpstream.CubicAmbientTopology

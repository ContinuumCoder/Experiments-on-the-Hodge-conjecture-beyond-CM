import MumfordUpstream.CubicWitnessRegularResidueTriangle
import MumfordUpstream.CubicWitnessResidueLocallyConstantReadout
import MumfordUpstream.CubicWitnessRegularLocalMeridian
import MumfordUpstream.CubicWitnessRegularLocallyConstantOrientationScalar
import MumfordUpstream.ComplexLocalizationBoundaryScalar
import MumfordUpstream.ComplexOpenInjectiveCoefficientScalar
import MumfordUpstream.ResidueTriangleClosedScalar

/-! The normalized analytic residue and the ordinary connecting
morphism of the original regular pair agree up to one nonzero scalar. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientSeparation CubicProjectiveTopology
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev A := W.Sheaf Ab
private abbrev i : Z ⟶ W := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev p := TopCat.Sheaf.pushforward Ab i
private abbrev C := (sheafForget Z).obj (locallyConstantSheaf Z)
private abbrev U := witnessRegularLocalizationOpen
private abbrev T := witnessRegularLocalizationTriangle
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint

local instance residueBoundaryAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance residueBoundaryAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueBoundaryRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance residueBoundaryMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono
local instance residueBoundaryDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance residueBoundaryConnected : ConnectedSpace Z := by
  let : PathConnectedSpace compactWitnessRegularOpen := cubicRegularTop_pathConnected
  let : PathConnectedSpace Z := witnessOriginalRegularPointHomeomorph.pathConnectedSpace
  infer_instance
private abbrev H := DerivedCategory.Plus.homologyFunctor A 1
private abbrev F := DerivedCategory.Plus.singleFunctor A 1
private abbrev b := witnessRegularLogLocalizationMap
private abbrev lt (s : ℂ) := F.map (p.map (locallyConstantComplexScalar Z s))
private abbrev o := witnessRegularLocallyConstantLocalizationOrientation
private abbrev k := witnessRegularSignedClosedResidueIso

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)
  (hRows : ∀ q, (ShortComplex.mk (a.f (q+1)) (r q) (har q)).ShortExact)

private abbrev R := witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows

theorem witnessRegularResidueBoundaryComparison
    (φ₃ : ℂ → ((R r hr₀ hr har hRows).obj₃ ⟶ (R r hr₀ hr har hRows).obj₃))
    (hResidue : ∀ s, witnessRegularAnalyticLogDerivedScalar s ≫ (R r hr₀ hr har hRows).mor₂ =
      (R r hr₀ hr har hRows).mor₂ ≫ φ₃ s)
    (hClosed : ∀ s, φ₃ s ≫ k.hom = k.hom ≫ lt s) :
    ∃ s : ℂ, s ≠ 0 ∧ (R r hr₀ hr har hRows).mor₂ ≫ k.hom ≫ lt s ≫ o.hom = b ≫ T.mor₂ := by
  let R₀ := R r hr₀ hr har hRows
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  have hI' : Topology.IsInducing i :=
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion).isInducing
  have hR : R₀ ∈ distTriang _ := witnessRegularAnalyticResidueTriangle_distinguished r hr₀ hr har hRows
  have hT : T ∈ distTriang _ := ordinaryLocalizationTriangle_distinguished W U
  let : R₀.obj₁.IsLE 0 := witnessRegularAnalyticResidueTriangle_firstIsLE r hr₀ hr har hRows
  let : R₀.obj₃.IsLE 1 := witnessRegularAnalyticResidueTriangle_thirdIsLE r hr₀ hr har hRows
  let : T.obj₃.IsLE 1 := witnessRegularLocalization_pure.1
  let : T.obj₃.IsGE 1 := witnessRegularLocalization_pure.2
  let : Epi (H.map R₀.mor₂) :=
    triangle_homology_mor₂_epi_of_isLE R₀ hR 1 (t.isLE_of_le _ 0 1 (by decide))
  let e : R₀.obj₁ ≅ T.obj₁ := witnessRegularHolomorphicConstantIso
  have hLE : T.obj₁.IsLE 0 := t.isLE_of_iso e 0
  let : Mono (H.map T.mor₂) :=
    triangle_homology_mor₂_mono_of_isLE T hT 1 hLE
  have hTop (s : ℂ) : witnessRegularLocalizationOpenScalar s ≫ T.mor₂ =
      T.mor₂ ≫ ordinaryLocalizationSupportScalar W U s :=
    (ordinaryLocalizationBoundary_scalar_of_right W U s (witnessRegularLocalizationOpenScalar s)
      (additiveLocalizationArrowIso_right_scalar U s)).symm
  apply residueTriangle_comparison_nonzeroScalar_of_secondArrows i hI' R₀ T hR hT
    witnessRegularHolomorphicConstantIso.hom b
    (witnessRegularAnalyticResidueTriangle_firstSquare r hr₀ hr har hRows)
    witnessRegularLogLocalizationMap_homology_nonzero k o
    witnessRegularAnalyticLogDerivedScalar φ₃ witnessRegularLocalizationOpenScalar
    (ordinaryLocalizationSupportScalar W U) hResidue hTop
    witnessRegularLogLocalizationMap_scalar hClosed witnessRegularLocallyConstantLocalizationOrientation_scalar

#print axioms witnessRegularResidueBoundaryComparison

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

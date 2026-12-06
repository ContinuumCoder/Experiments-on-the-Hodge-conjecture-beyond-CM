import MumfordUpstream.CubicWitnessCompactRegularBoundaryFromNormalizedResidue
import MumfordUpstream.CubicWitnessRegularResidueBoundaryComparison

/-! Combining the regular residue comparison with the compact
logarithmic lift gives the boundary on the original cubic pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev V := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev A := T.Sheaf Ab
private abbrev i : V ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev p := TopCat.Sheaf.pushforward Ab i
private abbrev E := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint
local instance regularAnalyticBoundaryDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance regularAnalyticBoundaryCoefficientsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance regularAnalyticBoundaryEvaluationAdd : E.Additive := ⟨by intros; rfl⟩
local instance regularAnalyticBoundaryIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularAnalyticBoundaryNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance regularAnalyticBoundaryIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularAnalyticBoundaryMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono

private abbrev G := E.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev S := DerivedCategory.Plus.singleFunctor A 1
private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd
private abbrev k := witnessRegularSignedClosedResidueIso
private abbrev m (s : ℂ) := S.map (p.map (locallyConstantComplexScalar V s))

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)
  (hRows : ∀ q, (ShortComplex.mk (a.f (q+1)) (r q) (har q)).ShortExact)

private abbrev R := witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows
private abbrev κ := (R r hr₀ hr har hRows).mor₂ ≫ k.hom

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

theorem witnessFilteredRegularPoleBoundary_of_analyticResidue
    (φ : ℂ → ((R r hr₀ hr har hRows).obj₃ ⟶ (R r hr₀ hr har hRows).obj₃))
    (hScalar : ∀ s, witnessRegularAnalyticLogDerivedScalar s ≫ (R r hr₀ hr har hRows).mor₂ =
      (R r hr₀ hr har hRows).mor₂ ≫ φ s)
    (hClosed : ∀ s, φ s ≫ k.hom = k.hom ≫ m s)
    (hResidue : ∀ w,
      G.map (κ r hr₀ hr har hRows) (witnessCompactNormalizedLogEval h₀ h₁ hA hdet D hD hForm w) =
        witnessRegularShiftedClosedThomBetti.hom
          (witnessCompactNormalizedResidueEval h₀ h₁ hA hdet D hD hForm w)) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm := by
  obtain ⟨s,hs,h⟩ := witnessRegularResidueBoundaryComparison r hr₀ hr har hRows φ hScalar hClosed
  apply witnessFilteredRegularPoleBoundary_of_normalizedResidue h₀ h₁ hA hdet D hD hForm
    (κ r hr₀ hr har hRows) s hs _ hResidue
  exact (Category.assoc _ _ _).trans h

#print axioms witnessFilteredRegularPoleBoundary_of_analyticResidue

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

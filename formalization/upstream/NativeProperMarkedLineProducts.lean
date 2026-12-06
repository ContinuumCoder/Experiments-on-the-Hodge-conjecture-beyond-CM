import MumfordUpstream.NativeSmoothLineChart
import MumfordUpstream.ProperLineWindow
import MumfordUpstream.SchemeProjectiveFamilyPointProper

/-! A proper smooth branch-line family with the local boundary charts has marked product neighborhoods. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace Topology
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.StratifiedProductFiber
open Mumford.Cubic
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsSeparated X.hom]
  [T2Space (schemeComplexPoints X)] (d : Polynomial ℂ)

abbrev principalLineWindow : Opens ℂ := ⟨{t | d.eval t ≠ 0}, d.continuous.isOpen_preimage _ isOpen_ne⟩

def principalLinePointMap (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) :
    TopCat.of (schemeComplexPoints X) ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨scalarLineProjection d f,continuous_subtype_val.comp
    ((gaussianPrincipalParameterHomeomorph d).continuous.comp (schemeComplexPointsFunctor.map f).hom.continuous)⟩

abbrev markedOpenPoints (U : X.left.Opens) := (schemeAnalyticOpen X U : Set (schemeComplexPoints X))

/-- Properness follows from one fixed projective embedding, while only
the boundary points need the additional marked coordinate calculation. -/
theorem exists_nativeMarkedLineProduct {P : Over complexBase} [CompactSpace (schemeComplexPoints P)]
    (f : X ⟶ affineSchemeOver ℂ (Localization.Away d)) [Smooth f.left]
    (j : X ⟶ productScheme P (affineSchemeOver ℂ (Localization.Away d))) [IsClosedImmersion j.left]
    (hj : j ≫ productRight P _ = f) (U : X.left.Opens)
    (hBoundary : HasNativeBoundaryCharts d f U) (s : ℂ) (hs : s ∈ principalLineWindow d) :
    ∃ V : Opens ℂ, s ∈ V ∧ V ≤ principalLineWindow d ∧ ContractibleSpace V ∧
      Nonempty (StratifiedProductChart (principalLinePointMap d f) (markedOpenPoints U) s V) := by
  let q : schemeComplexPoints X → principalLineWindow d :=
    (gaussianPrincipalParameterHomeomorph d) ∘ schemeComplexPoints.map f
  have hq : IsProperMap q := (gaussianPrincipalParameterHomeomorph d).isProperMap.comp
    (schemePointMap_proper_of_closedProduct f j hj)
  let : LocallyCompactSpace (principalLineWindow d) := (principalLineWindow d).isOpen.locallyCompactSpace
  let : SigmaCompactSpace (principalLineWindow d) := inferInstance
  let : SigmaCompactSpace (schemeComplexPoints X) := sigmaCompactSpace_of_isProperMap q hq
  let Y := (markedOpenPoints U)ᶜ
  have hY : IsClosed Y := (schemeAnalyticOpen X U).isOpen.isClosed_compl
  have hC : HasRelativeNormalCrossingCharts (I := 𝓘(ℝ,NativeModel X)) (principalLinePointMap d f) Y
      (principalLineWindow d) := by
    intro x _
    by_cases hx : x.underlying ∈ U
    · exact nativeNormalChart_of_smoothInterior d f U x hx
    · exact hBoundary x hx
  have h := exists_stratifiedProduct_of_localNormalCrossings_overOpen
    (principalLinePointMap d f) Y hY (principalLineWindow d) s hs
    (fun O hO => openBaseProjection_proper_of_window (principalLineWindow d) q hq O hO) hC
  simpa only [Y,compl_compl] using h

#print axioms exists_nativeMarkedLineProduct

end
end MumfordUpstream.RelativeBoundaryCoordinates

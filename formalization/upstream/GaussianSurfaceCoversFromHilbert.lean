import MumfordUpstream.GaussianTateHilbertMultisections
import MumfordUpstream.CurveHilbertCoverCompactification
import MumfordUpstream.CurveFiniteEtaleCommonParameter
import MumfordUpstream.GaussianCompactSurfaceEtaleCover

/-! The literal Hilbert multisections of a Tate surface basis yield
finite covering curves on one common affine parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.GenericMultisection
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveFiniteSurfaceLeray
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev A := Spec (.of ℂ[X])
private abbrev B := compactPeriodParameterLine
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev op (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

set_option genSizeOf false in
set_option genInjectivity false in
/-- Compact data for one actual Hilbert covering map. -/
structure CompletedHilbertMultisection {U V : CS} (x : U ⟶ V) (q : V ⟶ B) (g : ℂ[X]) where
  E : Variety
  immersion : U ⟶ E.toOver
  parameter : E.toOver ⟶ B
  dimension : E.complexDimension = 1
  finite : IsFinite parameter.left
  openImmersion : IsOpenImmersion immersion.left
  etale : Etale (parameter.left ∣_ op g)
  nonempty : Nonempty (parameter.left ⁻¹ᵁ op g)
  paramCommutes : immersion ≫ parameter = x ≫ q
  paramPullback : IsPullback x.left immersion.left q.left parameter.left

def CompletedHilbertMultisection.cover {U V : CS} {x : U ⟶ V} {q : V ⟶ B} {g : ℂ[X]}
    (E : CompletedHilbertMultisection x q g) (hg : g ≠ 0) :
    CompactSurfaceCover (B := schemeComplexPointsFunctor.obj B) (gaussianPrincipalAnalyticParameter g) :=
  compactSurfaceCoverOfFiniteEtaleParameterMap E.parameter g E.dimension E.finite hg E.etale E.nonempty

/-- The actual classifying morphisms of all selected surfaces and the
smooth projective completions of their multisections can be retained
over a single principal open. -/
theorem exists_completedGaussianSurfaceMultisections {p : IncidenceIndex → ℂ}
    {Y : GaussianQuotientFamily p} {z : ℂ} (F : GaussianSmoothFibre Y z)
    {I : Type} [Finite I] (D : I → DimensionCycleSupport F.F 2)
    (hD : ∀ i, SurfaceHilbertMultisection F (D i))
    (compactify : CompactifyFiniteEtaleCoverOfLine) (g₀ : ℂ[X]) (hg₀ : g₀ ≠ 0) :
    ∃ g : ℂ[X], g ≠ 0 ∧ g₀ ∣ g ∧
      ∀ i, let C := gaussianFiniteFamilyProjectivePresentation Y
        ∃ (P : Polynomial ℚ)
          (a : Over.mk (gaussianFiniteFamilyPoint z) ⟶ (projectiveHilbertFamily C P).parameter)
          (G : (projectiveHilbertFamily C P).Components)
          (R : IrreducibleCloseds (reducedSupportScheme ((projectiveHilbertFamily C P).componentSupport G))),
          a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val ∧
          Hilbert.Functor.pullbackFamily _ a (projectiveHilbertFamily C P).universal =
            hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint z) F.hilbertFibreIso F.hilbertFibreIso_over (D i) ∧
          Nonempty (CompletedHilbertMultisection
            (hilbertMultisectionMap (projectiveHilbertFamily C P) G R (PrimeSpectrum.basicOpen g))
            (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)) g) := by
  classical
  let C := gaussianFiniteFamilyProjectivePresentation Y
  choose P a G hPoint hClass R U hGeneric hFinite hEt hSurj using hD
  let H (i : I) := projectiveHilbertFamily C (P i)
  let X (i : I) := reducedSupportScheme (R i)
  let f (i : I) : X i ⟶ A := reducedSupportι (R i) ≫ (H i).componentMap (G i)
  obtain ⟨g,hg,hgg,hCommon⟩ :=
    exists_commonFiniteEtalePrincipalOpen X f U hGeneric hFinite hEt hSurj g₀ hg₀
  refine ⟨g,hg,hgg,fun i => ?_⟩
  have hNew := hCommon i
  obtain ⟨E,ι,ν,hDim,hFin,hOpen,hEtale,hN,hComm,hPull⟩ :=
    exists_compactHilbertMultisection_etale_principal (H i) (G i) (R i) g hg compactify
      hNew.2.1 hNew.2.2.1 hNew.2.2.2
  exact ⟨P i,a i,G i,R i,hPoint i,hClass i,⟨⟨E,ι,ν,hDim,hFin,hOpen,hEtale,hN,hComm,hPull⟩⟩⟩

#print axioms exists_completedGaussianSurfaceMultisections

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

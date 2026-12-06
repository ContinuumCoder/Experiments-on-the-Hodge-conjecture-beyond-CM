import MumfordUpstream.GaussianHilbertRelativeProduct
import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import MumfordUpstream.CurveCompactRelativeSurfaceEtale
import MumfordUpstream.GaussianSmoothGeometricIntegral

/-! The actual transported Gaussian Hilbert family gives a rational
surface correspondence by closing its fundamental cycle. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveFlatFamilyFundamentalCycle
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open MumfordUpstream.ProjectiveSchemeCycleComparison

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev A := Spec (.of ℂ[X])
private abbrev V (g : ℂ[X]) : A.Opens := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)

variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)

private abbrev F := D.parameter
private abbrev U := Y.parameter.left ⁻¹ᵁ S g
private abbrev X := relativeProductOpen (F Y H G R g D) Y.parameter (U Y g)
private abbrev I := hilbertRelativeIdeal Y H G R g D

private instance hilbertRelativeAmbient_isNoetherian : IsNoetherian (X Y H G R g D).left := by
  let a := D.parameter
  let b := Y.parameter
  let M := relativeProduct a b
  let v := relativeSecond a b
  let : IsFinite a.left := D.finite
  let : IsFinite v.left := inferInstanceAs (IsFinite (pullback.snd a.left b.left))
  let : IsNoetherian Y.W.toOver.left := Y.W.presentation.projective.isNoetherian
  let : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian v.left
  let : CompactSpace M.left := QuasiCompact.compactSpace_of_compactSpace v.left
  let : IsNoetherian M.left := ⟨⟩
  let j := relativeProductOpenInclusion a b (U Y g)
  let : IsOpenImmersion j.left := inferInstance
  change IsNoetherian (relativeProductOpen a b (U Y g)).left
  let : IsLocallyNoetherian (relativeProductOpen a b (U Y g)).left :=
    LocallyOfFiniteType.isLocallyNoetherian j.left
  let : CompactSpace (relativeProductOpen a b (U Y g)).left := by
    let : QuasiCompact j.left := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace j.left
  exact ⟨⟩

private instance hilbertRelativeSubscheme_isNoetherian : IsNoetherian (I Y H G R g D).subscheme := by
  let j := (I Y H G R g D).subschemeι
  let : IsLocallyNoetherian (I Y H G R g D).subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  let : CompactSpace (I Y H G R g D).subscheme := QuasiCompact.compactSpace_of_compactSpace j
  exact ⟨⟩

/-- The dimension-three cycle of the actual relative Hilbert subscheme,
with multiplicities given by its generic local rings. -/
def hilbertSurfaceCycle : SchemeDimensionCyclePoint (X Y H G R g D).hom 3 →₀ ℚ :=
  subschemeCycle (X Y H G R g D) (I Y H G R g D) 3

/-- The actual Hilbert multisection produces an algebraic
correspondence on the compact covering curve and the Gaussian total space,
with the original scheme and fundamental cycle over the selected open. -/
theorem exists_gaussianHilbertSurfaceCorrespondence_preservingProjections
    [Smooth (Y.parameter.left ∣_ S g)] [GaussianIntegralPrincipalFibres Y g]
    (hW : Y.W.complexDimension = 5) :
    ∃ (M : Variety) (T : M.toOver ⟶ (nativeProduct D.E Y.W).toOver)
      (j : X Y H G R g D ⟶ M.toOver) (hT : IsProper T.left) (hj : IsOpenImmersion j.left)
      (hM : M.complexDimension = 5) (w : RationalDimensionCycle M 2) (Z : CurveCorrespondence D.E Y.W),
      Z = relativeSurfaceCorrespondence D.dimension hW hM T hT w ∧
      j ≫ T = relativeProductOpenInclusion D.parameter Y.parameter (U Y g) ≫ relativeInclusion D.parameter Y.parameter ∧
      (T ≫ nativeProductFst D.E Y.W) ≫ D.parameter = (T ≫ nativeProductSnd D.E Y.W) ≫ Y.parameter ∧
      IsPullback (relativeProductOpenSecond D.parameter Y.parameter (U Y g)).left j.left
        (U Y g).ι (T ≫ nativeProductSnd D.E Y.W).left ∧
      @openOverGradedRestriction _ _ (hilbertRelativeAmbient_isNoetherian Y H G R g D) j hj 3
        (projectiveToSchemeSurfaceCycle M 3 (hM.symm.trans M.complexDimension_eq_transcendenceDimension) w) =
          hilbertSurfaceCycle Y H G R g D := by
  let B := compactPeriodParameterLine
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsFinite D.parameter.left := D.finite
  let : Etale (D.parameter.left ∣_ S g) := D.etale
  let : Nonempty (D.parameter.left ⁻¹ᵁ S g) := D.nonempty
  let : IsProper Y.W.toOver.hom := Y.W.presentation.projective.isProper
  let : IsProper (Y.parameter.left ≫ B.hom) := Y.parameter.w.symm ▸ inferInstance
  let : IsProper Y.parameter.left := IsProper.of_comp Y.parameter.left B.hom
  obtain ⟨M,T,j,hT,hj,hM,hN,w,Z,hZ,hComp,hBase,hPB,hRes⟩ :=
    exists_compactRelativeSurface_preservingProjections D.parameter Y.parameter (S g) D.dimension hW
      (hilbertSurfaceCycle Y H G R g D)
  exact ⟨M,T,j,hT,hj,hM,w,Z,hZ,hComp,hBase,hPB,hRes⟩

theorem exists_gaussianHilbertSurfaceCorrespondence
    [Smooth (Y.parameter.left ∣_ S g)] [GaussianIntegralPrincipalFibres Y g]
    (hW : Y.W.complexDimension = 5) :
    ∃ (M : Variety) (T : M.toOver ⟶ (nativeProduct D.E Y.W).toOver)
      (j : X Y H G R g D ⟶ M.toOver) (hT : IsProper T.left) (hj : IsOpenImmersion j.left)
      (hM : M.complexDimension = 5) (w : RationalDimensionCycle M 2) (Z : CurveCorrespondence D.E Y.W),
      Z = relativeSurfaceCorrespondence D.dimension hW hM T hT w ∧
      (T ≫ nativeProductFst D.E Y.W) ≫ D.parameter = (T ≫ nativeProductSnd D.E Y.W) ≫ Y.parameter ∧
      IsPullback (relativeProductOpenSecond D.parameter Y.parameter (U Y g)).left j.left
        (U Y g).ι (T ≫ nativeProductSnd D.E Y.W).left ∧
      @openOverGradedRestriction _ _ (hilbertRelativeAmbient_isNoetherian Y H G R g D) j hj 3
        (projectiveToSchemeSurfaceCycle M 3 (hM.symm.trans M.complexDimension_eq_transcendenceDimension) w) =
          hilbertSurfaceCycle Y H G R g D := by
  obtain ⟨M,T,j,hT,hj,hM,w,Z,hZ,_,hB,hP,hR⟩ :=
    exists_gaussianHilbertSurfaceCorrespondence_preservingProjections Y H G R g D hW
  exact ⟨M,T,j,hT,hj,hM,w,Z,hZ,hB,hP,hR⟩

#print axioms hilbertSurfaceCycle
#print axioms exists_gaussianHilbertSurfaceCorrespondence_preservingProjections
#print axioms exists_gaussianHilbertSurfaceCorrespondence

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

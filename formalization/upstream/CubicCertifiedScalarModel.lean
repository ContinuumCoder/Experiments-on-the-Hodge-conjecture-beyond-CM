import MumfordUpstream.CubicCertifiedMovingSmooth
import MumfordUpstream.CubicCertifiedScalarDensity
import MumfordUpstream.CubicCertifiedScalarSign

/-! The smooth integral scalar model retains the original regular cubic
as a marked dense open. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicWitnessFiniteAffineAmbient CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev A (q : CertifiedCubicPlaneParameter) := coefficients q.val.rows q.val.2
private abbrev p (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (certifiedFrameEval q))
private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (Z : RelativeClosedCubic C) (D : Fin 2 → Fin 4 → BranchPolynomial R)
  (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev X := strictTransformScheme (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev j := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev U := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z

theorem certifiedScalarParameter_over (q : CertifiedCubicPlaneParameter) : p q ≫ b = 𝟙 complexBase := by
  have h : (certifiedFrameEval q).comp (algebraMap ℂ R) = RingHom.id ℂ :=
    RingHom.ext (certifiedFrameEvalAlg q).commutes
  change Spec.map (CommRingCat.ofHom (certifiedFrameEval q)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,h,CommRingCat.ofHom_id,Spec.map_id]

theorem certifiedScalarStrict_smooth (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) ⊆ range (movingSectionAmbientPoint q.val.rows q.val.2)) :
    Smooth (pullback.snd (f Z D hD) (p q)) := by
  apply certifiedStrictMovingSmooth_of_baseChange Z D hD hCharts (p q) (𝟙 (Spec (.of ℂ)))
  intro y hy
  have hy' : y = 𝟙 _ := (Category.comp_id y).symm.trans hy
  exact ⟨q,hy' ▸ Category.id_comp _,hJ⟩

/-- Integral scalar fibres and their entire regular opens are obtained
from one and the same compact model. -/
theorem exists_certifiedScalarStrict_integralMarked (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    [IsIntegral (cubicDivisorScheme (A q))] :
    ∃ (hI : IsIntegral (pullback (f Z D hD) (p q)))
      (u : movingCubicRegularOver q.val hJ ⟶ Over.mk (pullback.snd (f Z D hD) (p q))),
      ∃ hu : IsOpenImmersion u.left, letI := hu
      u.left.opensRange = pullback.fst (f Z D hD) (p q) ⁻¹ᵁ U Z D hD ∧
      u.left ≫ pullback.fst (f Z D hD) (p q) ≫ j Z D hD ≫ (M D hD).toBase =
        (movingCubicRegularInclusion q.val hJ).left ≫ cubicDivisorToAmbient (A q) ≫
          cubicComplexAmbientFibre (certifiedFrameEvalAlg q) := by
  obtain ⟨u,hu,hU,hMu⟩ := exists_certifiedScalarStrict_markedOpen D hD Z q hJ
  let : IsOpenImmersion u.left := hu
  let : IsIntegral (cubicFamilyAlgebraicOver (A q)).left :=
    inferInstanceAs (IsIntegral (cubicDivisorScheme (A q)))
  let : Nonempty (movingCubicRegularOver q.val hJ).left := movingCubicRegularOver_nonempty q.val hJ
  let : IsIntegral (movingCubicRegularOver q.val hJ).left :=
    isIntegral_of_isOpenImmersion (movingCubicRegularInclusion q.val hJ).left
  let W := Over.mk (pullback.snd (f Z D hD) (p q))
  let : Smooth W.hom := certifiedScalarStrict_smooth Z D hD hCharts q hJ.le
  have hd : DenseRange u.left := by
    change Dense (range u.left)
    rw [← Scheme.Hom.coe_opensRange,hU]
    exact certifiedScalarStrict_regularOpen_dense Z D hD hCharts q
  exact ⟨isIntegral_of_smooth_dense_open (X := W) u hd,u,hu,hU,hMu⟩

#print axioms certifiedScalarStrict_smooth
#print axioms exists_certifiedScalarStrict_integralMarked

end
end MumfordUpstream.CubicAmbientTopology

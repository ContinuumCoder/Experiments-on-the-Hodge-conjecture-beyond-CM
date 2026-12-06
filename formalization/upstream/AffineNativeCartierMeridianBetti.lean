import MumfordUpstream.AffineNativeCartierMeridianChart
import MumfordUpstream.HolomorphicFormChartTransport
import MumfordUpstream.NormalChartHolomorphicMeridianReadout
import MumfordUpstream.NormalChartOpenMeridianNonvanishing
import MumfordUpstream.AffinePrincipalImmersionNormalPair

/-! The actual affine Cartier meridian is closed and has the ordinary
Betti class of its transverse equation on the punctured chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential HomologicalComplex
open MumfordUpstream.AffineNativeForms MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.HolomorphicBettiIntegration MumfordUpstream.ComplexNormalChartCohomology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]

private abbrev Y := affineOver A
private abbrev D (g : A) := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)
  (g : A) (hg : IsRegular g) (hd : ∀ x, D A g x ∉ j.left.opensRange)
  (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
  (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j))

private abbrev S := (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints (Y A)))
private abbrev T := (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))
private abbrev R := principalComplementChartSource j Q
private abbrev c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement

private abbrev ordinaryMeridian :=
  (analyticCartierLogComplementMap j (D A g) 1 (affineDivisorSchemeInclusion_invertible A g hg) hd).val.app
    (op (S A Q)) (analyticUnitSectionOn (Y A) (S A Q)
      (affineLogNumeratorSection A 1 g hg (nativeLogMeridian g)))

private abbrev normalProjection := normalCoordinateProjection (T A Q)

include hEquation

/-- Read the actual Cartier section directly on the scheme complement
in the original coordinate, before forming its ordinary Betti class. -/
theorem affineNativeCartierMeridian_normalPullback :
    ordinaryMeridian A j Q g hg hd =
      κ • HolomorphicPullback.pullback (normalProjection A Q ∘ c A j Q hQ hQ' hComplement)
        ((normalCoordinateProjection_smooth (T A Q)).comp (c A j Q hQ hQ' hComplement).contMDiff)
        1 normalizedHolomorphicMeridian := by
  let c₀ := c A j Q hQ hQ' hComplement
  let m := normalProjection A Q
  let hm := normalCoordinateProjection_smooth (T A Q)
  let r := HolomorphicPullback.pullback c₀ c₀.contMDiff 1
  have h := affineNativeCartierMeridian_chart A j Q hQ hQ' g hg hd hEquation hComplement
  have h' := congrArg r h
  rw [r.map_smul] at h'
  change HolomorphicPullback.pullback c₀ c₀.contMDiff 1
      (HolomorphicPullback.pullback c₀.symm c₀.symm.contMDiff 1 (ordinaryMeridian A j Q g hg hd)) =
    κ • HolomorphicPullback.pullback c₀ c₀.contMDiff 1
      (HolomorphicPullback.pullback m hm 1 normalizedHolomorphicMeridian) at h'
  have hleft := MumfordUpstream.HolomorphicFormChartTransport.holomorphicPullback_diffeomorph_symm
    c₀.symm 1 (ordinaryMeridian A j Q g hg hd)
  change HolomorphicPullback.pullback c₀ c₀.contMDiff 1
      (HolomorphicPullback.pullback c₀.symm c₀.symm.contMDiff 1 (ordinaryMeridian A j Q g hg hd)) =
    ordinaryMeridian A j Q g hg hd at hleft
  rw [hleft, ← HolomorphicPullback.pullback_comp] at h'
  exact h'

/-- The punctured scheme chart carries an actual closed logarithmic
cochain, whose readout is the ordinary pullback of the prescribed
meridian. -/
theorem affineNativeCartierMeridian_betti :
    let c₀ := c A j Q hQ hQ' hComplement
    let m := normalProjection A Q ∘ c₀
    let hm := (normalCoordinateProjection_smooth (T A Q)).comp c₀.contMDiff
    ∃ z : Representatives.cochainCocycles (DeRhamComplex.complex (E U) (R A j Q)) 1,
      z.val = ordinaryMeridian A j Q g hg hd ∧
      holomorphicCohomologyToBetti (E U) (R A j Q) 1
          (Representatives.cochainClass _ 1 z) =
        κ • Functor.singularCohomologyPullback C (TopCat.ofHom ⟨m,hm.continuous⟩) 1
          normalizedMeridianBettiClass := by
  intro c₀ m hm
  let K := DeRhamComplex.complex ℂ puncturedPlane
  let z : Representatives.cochainCocycles K 1 :=
    ⟨normalizedHolomorphicMeridian,(Representatives.mem_cochainCocycles_iff K 1 _).mpr
      normalizedHolomorphicMeridian_closed⟩
  let T₀ := HolomorphicPullback.pullbackCochainMap m hm
  let C₀ := Representatives.cochainCocycles (DeRhamComplex.complex (E U) (R A j Q)) 1
  let v : C₀ := RepresentativesNaturality.cochainCocycleMap T₀ 1 z
  let w : C₀ := κ • v
  refine ⟨w,?_,?_⟩
  · change κ • HolomorphicPullback.pullback m hm 1 normalizedHolomorphicMeridian =
      ordinaryMeridian A j Q g hg hd
    exact (affineNativeCartierMeridian_normalPullback A j Q hQ hQ' g hg hd hEquation hComplement).symm
  change holomorphicCohomologyToBetti _ _ 1 (Representatives.cochainClass _ 1 (κ • v)) = _
  rw [map_smul,map_smul,holomorphicCocycleToBetti_pullback]
  exact congrArg (fun a => κ • Functor.singularCohomologyPullback C (TopCat.ofHom ⟨m,hm.continuous⟩) 1 a)
    normalizedHolomorphicMeridian_class_betti

#print axioms affineNativeCartierMeridian_betti

omit hEquation in
theorem affinePrincipalCartierMeridian_betti_nonzero
    {N₀ : Type} [NormedAddCommGroup N₀] [NormedSpace ℂ N₀] [NormedSpace ℝ N₀]
    [IsScalarTower ℝ ℂ N₀] [FiniteDimensional ℂ N₀]
    [IsIntegral (affinePrincipalComplementOver A g).left] [Smooth (affinePrincipalComplementOver A g).hom]
    (Q₀ : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N₀ × ℂ))
    (h₁ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N₀ × ℂ) ω Q₀ Q₀.source)
    (h₂ : ContMDiffOn 𝓘(ℂ,N₀ × ℂ) 𝓘(ℂ,E (Y A)) ω Q₀.symm Q₀.target)
    (he : ∀ y ∈ Q₀.source, (Q₀ y).2 = RegularFunctions.globalEvaluation y (affineTopEquation A g))
    (hx : ∃ x : schemeComplexPoints (affineOver (Mumford.Cubic.hypersurfaceRing g)),
      schemeComplexPoints.map (affinePrincipalDivisorMap A g) x ∈ Q₀.source) :
    let j₀ := affinePrincipalComplementInclusion A g
    let R₀ := R A j₀ Q₀
    ∃ z : Representatives.cochainCocycles (DeRhamComplex.complex (E (affinePrincipalComplementOver A g)) R₀) 1,
      z.val = ordinaryMeridian A j₀ Q₀ g hg (affinePrincipalComplement_divisor_disjoint A g) ∧
      holomorphicCohomologyToBetti _ R₀ 1 (Representatives.cochainClass _ 1 z) ≠ 0 := by
  intro j₀ R₀
  obtain ⟨x,hx⟩ := hx
  let J := schemeComplexPointsFunctor.map j₀
  let e₀ := Open.AffineIsoEvaluation.openPointHomeomorph (Y A) (affinePrincipalComplementOpen A g)
  let B : Opens (schemeComplexPointsFunctor.obj (Y A)) :=
    Open.AffineIsoEvaluation.analyticOpen (Y A) (affinePrincipalComplementOpen A g)
  let e : (schemeComplexPointsFunctor.obj (affinePrincipalComplementOver A g)) ≅ TopCat.of B :=
    TopCat.isoOfHomeo e₀
  have hJ : J = e.hom ≫ B.inclusion' := by
    ext y
    rfl
  have hB : B.carrier =
      (Set.range (schemeComplexPoints.map (affinePrincipalDivisorMap A g)))ᶜ := by
    ext y
    have h := affinePrincipalComplement_point_mem_range_iff A g y
    have h' := affinePrincipalDivisorPoint_mem_range_iff A g y
    have hRange : y ∈ B ↔ y ∈ Set.range (schemeComplexPoints.map j₀) :=
      ⟨fun hy => ⟨e₀.symm ⟨y,hy⟩,congrArg Subtype.val (e₀.apply_symm_apply ⟨y,hy⟩)⟩,
        by rintro ⟨a,rfl⟩; exact (e₀ a).property⟩
    exact hRange.trans (h.trans (not_congr h').symm)
  obtain ⟨P,hP,hPnormal⟩ := exists_affinePrincipalImmersionNormalPair A g Q₀ x hx he
  let V := S A Q₀
  have hPV : P.neighborhood ⊆ V := by
    intro y hy
    have hy' := P.neighborhood_subset_source hy
    rwa [hP] at hy'
  have hC (y : schemeComplexPoints (Y A)) (hy : y ∈ Q₀.source) :
      (Q₀ y).2 ≠ 0 ↔ y ∈ Set.range (schemeComplexPoints.map j₀) :=
    (congrArg (· ≠ 0) (he y hy)).to_iff.trans (affinePrincipalComplement_point_mem_range_iff A g y).symm
  obtain ⟨z,hz,hBetti⟩ := affineNativeCartierMeridian_betti A j₀ Q₀ h₁ h₂ g hg
    (affinePrincipalComplement_divisor_disjoint A g) he hC
  let c₀ := c A j₀ Q₀ h₁ h₂ hC
  let m := normalProjection A Q₀ ∘ c₀
  let hm := (normalCoordinateProjection_smooth (T A Q₀)).comp c₀.contMDiff
  let q := TopCat.ofHom ⟨m,hm.continuous⟩
  refine ⟨z,hz,?_⟩
  rw [hBetti]
  apply smul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero)
  apply normalChartMeridian_pullback_ne_zero P B hB J e hJ V hPV q
  intro y
  apply Subtype.ext
  let a := normalChartToOpenPreimage P B hB J e hJ V hPV y
  have ha : J a.val = y.val.val := normalChartToOpenPreimage_ambient P B hB J e hJ V hPV y
  change (Q₀ (J a.val)).2 = P.normalCoordinate y.val
  rw [ha,he _ (hPV y.val.property),hPnormal]

#print axioms affinePrincipalCartierMeridian_betti_nonzero

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

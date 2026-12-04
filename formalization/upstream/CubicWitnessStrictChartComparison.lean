import MumfordUpstream.CubicWitnessCommonCubic
import MumfordUpstream.CubicWitnessCommonComplement
import MumfordUpstream.CubicWitnessNewtonChartEquations
import MumfordUpstream.CubicWitnessReesStrictImage
import MumfordUpstream.AffineKernelOffPrincipalOpen

/-! Comparing the actual compact strict transform with the principal
Newton strict equation on common affine étale charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem chartKernel_comap {T Z X Y : Scheme.{0}} {i : Z ⟶ Y}
    [IsClosedImmersion i] {v : T ⟶ X} {u : T ⟶ Z} {f : X ⟶ Y}
    (H : IsPullback v u f i) : i.ker.comap f = v.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f, ← H.isoPullback_inv_fst,
    Scheme.Hom.ker_comp_of_isIso]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev cubic := cubicDivisorToAmbient witnessCoefficients

variable (a : witnessAffineCenterUnion h₀ h₁ hA hdet D) (k : Fin 29) (j : Fin 2)
private abbrev R := witnessReesChartRing h₀ h₁ hA hdet D a
private abbrev A := witnessReesCubicRing h₀ h₁ hA hdet D a
private abbrev p := witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j
private abbrev q := witnessNewtonPolynomialPullback k (p h₀ h₁ hA hdet D j)
private abbrev localQuot :
    CommRingCat.of (R h₀ h₁ hA hdet D a) ⟶ CommRingCat.of (A h₀ h₁ hA hdet D a) :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

private theorem correctedCubic_chart_comap :
    ((witnessCorrectedNewtonInclusion h₀ h₁ hA hdet D j).ker.comap witnessNewtonToAmbient).comap
      (witnessNewtonPolynomialChart k) = (hypersurfaceInAmbient (q h₀ h₁ hA hdet D k j)).ker := by
  let F := p h₀ h₁ hA hdet D j
  let J := witnessCorrectedNewtonIdeal h₀ h₁ hA hdet D j
  let t := chartToNewtonBaseRing k
  let : Algebra NewtonAmbientRing P := t.toAlgebra
  have h := Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap (S := P) J
  have hJ : J.map t = Ideal.span {q h₀ h₁ hA hdet D k j} := by
    change (Ideal.span {rename variableIndex F}).map t = _
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun y : P => Ideal.span {y}) (witnessNewtonPolynomialChart_pullback_equation k F)
  rw [← Scheme.IdealSheafData.comap_comp, witnessNewtonPolynomialChart_toAmbient]
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker.comap (Spec.map (CommRingCat.ofHom t)) = _
  refine h.trans ?_
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map t)))).ker = _
  rw [hJ]
  rfl

private theorem originalCubic_chart_comap :
    (cubic.ker.comap (M h₀ h₁ hA hdet D hD).toBase).comap
      (witnessReesCompactChart h₀ h₁ hA hdet D hD a) =
        (Spec.map (localQuot h₀ h₁ hA hdet D a)).ker := by
  obtain ⟨_, H₀⟩ := witnessReesCubic_isPullback h₀ h₁ hA hdet D hD a
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion cubic (M h₀ h₁ hA hdet D hD).toBase]
  exact chartKernel_comap H₀.flip

private theorem strictCubic_chart_comap :
    (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap
      (witnessReesCompactChart h₀ h₁ hA hdet D hD a) =
        (affineLocalizationInclusion (localQuot h₀ h₁ hA hdet D a)
          (witnessReesExceptionalParameter h₀ h₁ hA hdet D a)).ker := by
  obtain ⟨_, H⟩ := witnessReesStrictImage_isPullback h₀ h₁ hA hdet D hD a
  let : IsClosedImmersion (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD) :=
    inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  refine (chartKernel_comap H.flip).trans ?_
  change (witnessReesRegularCubicInclusion h₀ h₁ hA hdet D a).ker.subschemeι.ker = _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  congr 1
  unfold witnessReesRegularCubicInclusion affineLocalizationInclusion
  rw [← Spec.map_comp]
  rfl

/-- The kernel ideals defining the two strict transforms agree on an
affine chart of the common pointed étale modification. The statement
retains the closed embeddings in that common chart. -/
private theorem strictChartComparison_of_baseIdeals
    {B : Type} [CommRing B] {S : CommRingCat.{0}}
    (u : CommRingCat.of (R h₀ h₁ hA hdet D a) ⟶ S) (v : CommRingCat.of P ⟶ S)
    [Flat (Spec.map u)] [Flat (Spec.map v)]
    (π : Spec S ⟶ Spec (.of B)) (f g : NewtonAmbientRing →+* B)
    (hIdeal : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g = ampleMonomialIdeal.map f)
    (hCubic : cubic.ker.comap (Spec.map (CommRingCat.ofHom g) ≫ witnessFiniteAffineEmbedding) =
      (witnessCorrectedNewtonInclusion h₀ h₁ hA hdet D j).ker.comap (Spec.map (CommRingCat.ofHom f)))
    (hu : (Spec.map u ≫ witnessReesCompactChart h₀ h₁ hA hdet D hD a) ≫ (M h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom g) ≫ witnessFiniteAffineEmbedding))
    (hv : (Spec.map v ≫ witnessNewtonPolynomialChart k) ≫ witnessNewtonToAmbient =
      π ≫ Spec.map (CommRingCat.ofHom f)) :
    (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap
        (Spec.map u ≫ witnessReesCompactChart h₀ h₁ hA hdet D hD a) =
      (hypersurfaceOpenInAmbient (q h₀ h₁ hA hdet D k j) (chartExceptionalEquation k)).ker.comap
        (Spec.map v) := by
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let q₀ := localQuot h₀ h₁ hA hdet D a
  let Q := q h₀ h₁ hA hdet D k j
  let q₁ := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Q}))
  let x₀ := witnessReesExceptionalParameter h₀ h₁ hA hdet D a
  let x₁ := chartExceptionalEquation k
  let j₀ := witnessReesCompactChart h₀ h₁ hA hdet D hD a
  let j₁ := witnessNewtonPolynomialChart k
  let d₀ := cubic
  let d₁ := witnessCorrectedNewtonInclusion h₀ h₁ hA hdet D j
  let : IsClosedImmersion (Spec.map q₀) := IsClosedImmersion.spec_of_surjective q₀ Ideal.Quotient.mk_surjective
  let : IsClosedImmersion (Spec.map q₁) := IsClosedImmersion.spec_of_surjective q₁ Ideal.Quotient.mk_surjective
  have h₀' : (d₀.ker.comap m).comap j₀ = (Spec.map q₀).ker :=
    originalCubic_chart_comap h₀ h₁ hA hdet D hD a
  have h₁' : (d₁.ker.comap witnessNewtonToAmbient).comap j₁ = (Spec.map q₁).ker :=
    correctedCubic_chart_comap h₀ h₁ hA hdet D k j
  have hC : (d₀.ker.comap m).comap (Spec.map u ≫ j₀) =
      (d₁.ker.comap witnessNewtonToAmbient).comap (Spec.map v ≫ j₁) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hu, hv]
    rw [Scheme.IdealSheafData.comap_comp _ π, Scheme.IdealSheafData.comap_comp _ π, hCubic]
  rw [Scheme.IdealSheafData.comap_comp _ (Spec.map u) j₀,
    Scheme.IdealSheafData.comap_comp _ (Spec.map v) j₁, h₀', h₁'] at hC
  have hU := witnessCommonNewton_outside_eq h₀ h₁ hA hdet D hD f g
    hIdeal π (Spec.map u ≫ j₀) (Spec.map v ≫ j₁) hu hv
  change ((Spec.map u ≫ j₀) ≫ m) ⁻¹ᵁ witnessModelOutside =
    ((Spec.map v ≫ j₁) ≫ witnessNewtonToAmbient) ⁻¹ᵁ affineCenterComplement ampleMonomialIdeal at hU
  rw [Category.assoc, Category.assoc, Scheme.Hom.comp_preimage (Spec.map u), Scheme.Hom.comp_preimage (Spec.map v),
    witnessReesCompactChart_outside h₀ h₁ hA hdet D hD a, witnessNewtonPolynomialChart_outside k] at hU
  have hK' : (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap j₀ =
      (affineLocalizationInclusion q₀ x₀).ker := strictCubic_chart_comap h₀ h₁ hA hdet D hD a
  rw [Scheme.IdealSheafData.comap_comp, hK']
  change (affineLocalizationInclusion q₀ x₀).ker.comap (Spec.map u) =
    (affineLocalizationInclusion q₁ x₁).ker.comap (Spec.map v)
  exact affineLocalizationKernel_same q₀ q₁ u v x₀ x₁ hC hU

/-- The equality of the strict ideals for the actual pointed étale
comparison of the compact witness and the corrected Newton model. -/
theorem witnessStrictChartComparison
    (d : NewtonAmbientRing) {S : CommRingCat.{0}}
    (u : CommRingCat.of (R h₀ h₁ hA hdet D a) ⟶ S) (v : CommRingCat.of P ⟶ S)
    [Flat (Spec.map u)] [Flat (Spec.map v)]
    (π : Spec S ⟶ Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)))
    (hIdeal : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map
        (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d) =
      ampleMonomialIdeal.map (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d))
    (hu : (Spec.map u ≫ witnessReesCompactChart h₀ h₁ hA hdet D hD a) ≫ (M h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫
        witnessFiniteAffineEmbedding))
    (hv : (Spec.map v ≫ witnessNewtonPolynomialChart k) ≫ witnessNewtonToAmbient =
      π ≫ Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d))) :
    (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).ker.comap
        (Spec.map u ≫ witnessReesCompactChart h₀ h₁ hA hdet D hD a) =
      (hypersurfaceOpenInAmbient (q h₀ h₁ hA hdet D k j) (chartExceptionalEquation k)).ker.comap
        (Spec.map v) :=
  strictChartComparison_of_baseIdeals h₀ h₁ hA hdet D hD a k j u v π
    (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d) (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)
    hIdeal (witnessCommonCubic_ideal_comap_eq h₀ h₁ hA hdet D j d) hu hv

#print axioms witnessStrictChartComparison

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient

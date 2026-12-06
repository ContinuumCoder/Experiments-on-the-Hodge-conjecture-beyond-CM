import MumfordUpstream.CubicWitnessModifiedAmbientVariety
import MumfordUpstream.CubicDivisorChartPoints
import OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure
import OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge
import OAI.AlgebraicGeometry.Foundations.Scheme.OpenFunctionField
import OAI.AlgebraicGeometry.Foundations.Scheme.StrictTranscendenceDrop
import OAI.NumberTheory.PowerFree.PureCuts

/-! The strict transform is an actual closed smooth divisor of the
integral smooth projective modification. Its codimension is computed on
the original cubic's nonempty principal projective chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicBaseProjection
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorCharts CubicCompactPivotChart
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients)
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option maxRecDepth 10000

private abbrev A := witnessCoefficients
private abbrev p : Fin 5 := 4
private abbrev Z := cubicDivisorScheme A
private abbrev d := cubicDivisorToAmbient A
private abbrev s := cubicDivisorProjection A ≫ structureMap ℂ
private abbrev t {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ Spec (.of ℂ)) :=
  TranscendenceDimension.schemeTranscendenceDimension f

local instance : IsIntegral Z := witnessCompactCubic_isIntegral

private theorem pivotCubicEquation_ne_zero (B : CubicCoefficients ℂ) : pivotEquation B true p ≠ 0 := by
  intro h
  let F := cubicChartForm B true
  apply cubicChartFraction_ne_zero F (cubicChartForm_ne_zero B true) p
  apply (SpaceChart.MvPolynomial.chartRingEquiv chartBase p).injective
  rw [map_zero]
  change SpaceChart.MvPolynomial.dehomogenizeAt chartBase p (Away.mk _ _ 3 F _) = _
  rw [SpaceChart.MvPolynomial.dehomogenizeAt_mk]
  exact h

/-- Each integral member of the projective cubic family has codimension
one, computed on its nonempty principal affine chart. -/
theorem cubicDivisor_codimension (B : CubicCoefficients ℂ) [IsIntegral (cubicDivisorScheme B)] :
    t cubicAmbientToComplex - t (cubicDivisorProjection B ≫ structureMap ℂ) = 1 := by
  let R := PivotRing p
  let f := pivotEquation B true p
  let J : Ideal R := Ideal.span {f}
  let a := ambientPivotChart true p
  let j := divisorPivotChart B true p
  let sB := cubicDivisorProjection B ≫ structureMap ℂ
  let : Nonempty (↥(Spec (.of (R ⧸ J)))) := nonempty_cubicPivotZSpec B true
  let : IsIntegral (Spec (.of (R ⧸ J))) := isIntegral_of_isOpenImmersion j
  let : IsDomain (R ⧸ J) := (affine_isIntegral_iff (.of (R ⧸ J))).mp inferInstance
  let : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  let : Algebra.FiniteType ℂ R := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ chartBase)
    (inferInstance : Algebra.FiniteType chartBase R)
  let : IsIntegral cubicAmbientScheme := cubicAmbientScheme_isIntegral
  have ha : (Algebra.trdeg ℂ R).toNat = t cubicAmbientToComplex := by
    have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion a cubicAmbientToComplex
    have ho : a ≫ cubicAmbientToComplex = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [cubicAmbient_structure_eq, ambientPivotChart_over]
    rw [ho, schemeTranscendenceDimension_spec_algebra] at h
    exact h
  have hj : (Algebra.trdeg ℂ (R ⧸ J)).toNat = t sB := by
    have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion j sB
    rw [divisorPivotChart_over, schemeTranscendenceDimension_spec_algebra] at h
    exact h
  have hMin : J ∈ (Ideal.span {f}).minimalPrimes := by
    change J ∈ J.minimalPrimes
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  have hBot : J ≠ ⊥ := by
    intro hj
    have hf : f ∈ J := Ideal.subset_span (Set.mem_singleton f)
    rw [hj, Ideal.mem_bot] at hf
    exact pivotCubicEquation_ne_zero B hf
  have hLT : (Algebra.trdeg ℂ (R ⧸ J)).toNat < (Algebra.trdeg ℂ R).toNat :=
    StrictTranscendenceDrop.trdeg_toNat_quotient_lt_of_prime_ne_bot (k := ℂ) J hBot
  have hUB := OAI.QuarticPowerFree.principal_minimal_trdeg_bound (K := ℂ) f J hMin
  have hFin : Algebra.trdeg ℂ (R ⧸ J) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hN := Cardinal.toNat_le_toNat hUB (Cardinal.add_lt_aleph0 hFin Cardinal.one_lt_aleph0)
  rw [Cardinal.toNat_add hFin Cardinal.one_lt_aleph0] at hN
  have hNat : (Algebra.trdeg ℂ R).toNat ≤ (Algebra.trdeg ℂ (R ⧸ J)).toNat + 1 := by
    simpa using hN
  calc
    t cubicAmbientToComplex - t sB = (Algebra.trdeg ℂ R).toNat - (Algebra.trdeg ℂ (R ⧸ J)).toNat :=
      congrArg₂ Nat.sub ha.symm hj.symm
    _ = 1 := by omega

/-- The original compact cubic has pure codimension one in the
projective-bundle ambient scheme. -/
theorem originalCubic_codimension : t cubicAmbientToComplex - t s = 1 :=
  cubicDivisor_codimension A

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev μ := witnessModificationStructure h₀ h₁ hA hdet D hD
private abbrev σ := witnessStrictStructure h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

local instance : IsIntegral (M h₀ h₁ hA hdet D hD).globalModel := witnessModification_isIntegral h₀ h₁ hA hdet D hD
local instance : IsIntegral (X h₀ h₁ hA hdet D hD) := witnessStrict_isIntegral h₀ h₁ hA hdet D hD

theorem witnessStrictStructure_codimension :
    t (μ h₀ h₁ hA hdet D hD) - t (σ h₀ h₁ hA hdet D hD) = 1 := by
  let m := M h₀ h₁ hA hdet D hD
  let μ₀ := μ h₀ h₁ hA hdet D hD
  let σ₀ := σ h₀ h₁ hA hdet D hD
  let : IsIntegral cubicAmbientScheme := cubicAmbientScheme_isIntegral
  let : IsIntegral m.globalModel := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let : IsIntegral Z := witnessCompactCubic_isIntegral
  let : IsIntegral (X h₀ h₁ hA hdet D hD) := witnessStrict_isIntegral h₀ h₁ hA hdet D hD
  let : Nonempty (↥(pullback (C := Scheme) m.outside.ι d)) := nonempty_witnessCubicOutside
  let a := pullback.fst m.outside.ι d
  let b := pullback.snd m.outside.ι d
  let : Nonempty m.outside.toScheme := Nonempty.map a inferInstance
  let : IsIntegral m.outside.toScheme := isIntegral_of_isOpenImmersion m.outside.ι
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd m.outside.ι d))
  let : IsIntegral (pullback m.outside.ι d) := isIntegral_of_isOpenImmersion b
  have hAmb : m.outsideInclusion ≫ μ₀ = m.outside.ι ≫ cubicAmbientToComplex := by
    rw [← Category.assoc, m.modelInclusion_toBase true]
    rfl
  have hμ := OpenFunctionField.schemeTranscendenceDimension_openImmersion m.outsideInclusion μ₀
  rw [hAmb, OpenFunctionField.schemeTranscendenceDimension_openImmersion] at hμ
  obtain ⟨j,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  let : IsOpenImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have hσ : j ≫ σ₀ = b ≫ s := by
    change j ≫ J h₀ h₁ hA hdet D hD ≫ m.toBase ≫ cubicAmbientToComplex = _
    rw [← Category.assoc j, H.w, Category.assoc, ← Category.assoc m.outsideInclusion,
      m.modelInclusion_toBase true]
    change a ≫ m.outside.ι ≫ cubicAmbientToComplex = _
    rw [← Category.assoc, pullback.condition, Category.assoc, cubicAmbient_structure_eq]
    rfl
  have hZ := OpenFunctionField.schemeTranscendenceDimension_openImmersion j σ₀
  rw [hσ, OpenFunctionField.schemeTranscendenceDimension_openImmersion] at hZ
  change TranscendenceDimension.schemeTranscendenceDimension μ₀ -
    TranscendenceDimension.schemeTranscendenceDimension σ₀ = _
  rw [← hμ, ← hZ]
  exact originalCubic_codimension

#print axioms witnessStrictStructure_codimension
#print axioms cubicDivisor_codimension
#print axioms witnessModifiedAmbientVariety

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

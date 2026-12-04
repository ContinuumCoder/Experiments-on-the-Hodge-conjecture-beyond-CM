import MumfordUpstream.PolarizationDivisor
import MumfordUpstream.NativeGradedProductKernels
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity

/-! # Algebraic inverse-pairing tensors for maps out of first cohomology -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Products.CupCohomology
open Mumford.GeometricCorrespondences Mumford.PolarizationTensor Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev H₁ (X : Variety) := X.rationalCohomology 1

private abbrev analytic (X : Variety) := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X.toOver

private abbrev complexification (X : Variety) := singularCohomologyComplexification (analytic X) 1

private def complexExternal (X Y : Variety) :
    Complexification (H₁ X) ⊗[ℂ] Complexification (H₁ Y) →ₗ[ℂ] (nativeProduct X Y).complexCohomology 2 :=
  let P := nativeProduct X Y
  let p := (P.complexBettiPullback (nativeProductFst X Y) 1).hom.comp (complexification X)
  let q := (P.complexBettiPullback (nativeProductSnd X Y) 1).hom.comp (complexification Y)
  TensorProduct.lift (((singularCohomologyCup (R := ℂ) (analytic P) 1 1).comp p).compl₂ q)

private theorem complexExternal_tmul (X Y : Variety)
    (x : Complexification (H₁ X)) (y : Complexification (H₁ Y)) :
    complexExternal X Y (x ⊗ₜ[ℂ] y) =
    singularCohomologyCup (analytic (nativeProduct X Y)) 1 1
      ((nativeProduct X Y).complexBettiPullback (nativeProductFst X Y) 1 (complexification X x))
      ((nativeProduct X Y).complexBettiPullback (nativeProductSnd X Y) 1 (complexification Y y)) := rfl

private theorem complexExternal_tmul_pure (X Y : Variety)
    (H : WeightOneHodgeStructure (H₁ X)) (J : WeightOneHodgeStructure (H₁ Y))
    (hH : IsCanonicalH1 X H) (hJ : IsCanonicalH1 Y J)
    (x : Complexification (H₁ X)) (y : Complexification (H₁ Y))
    (h : x ∈ H.holomorphic ∧ y ∈ J.antiholomorphic ∨ x ∈ H.antiholomorphic ∧ y ∈ J.holomorphic) :
    complexExternal X Y (x ⊗ₜ[ℂ] y) ∈ (nativeProduct X Y).pureBettiSubspace 1 1 := by
  rw [complexExternal_tmul]
  let P := nativeProduct X Y
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hH.1] at hx
    rw [hJ.2] at hy
    exact Kunneth.ProjectiveCupPurity.Constructions.projectiveCup_mem_pure P 1 0 0 1 _ _
      (P.complexBettiPullback_mem_pureBettiSubspace (nativeProductFst X Y) 1 0 hx)
      (P.complexBettiPullback_mem_pureBettiSubspace (nativeProductSnd X Y) 0 1 hy)
  · rw [hH.2] at hx
    rw [hJ.1] at hy
    exact Kunneth.ProjectiveCupPurity.Constructions.projectiveCup_mem_pure P 0 1 1 0 _ _
      (P.complexBettiPullback_mem_pureBettiSubspace (nativeProductFst X Y) 0 1 hx)
      (P.complexBettiPullback_mem_pureBettiSubspace (nativeProductSnd X Y) 1 0 hy)

private theorem complexExternal_rational (X Y : Variety) (u : H₁ X →ₗ[ℚ] H₁ Y)
    (z : H₁ X ⊗[ℚ] H₁ X) :
    complexExternal X Y (TensorProduct.map LinearMap.id (u.baseChange ℂ) (complexify z)) =
      (nativeProduct X Y).rationalCohomologyInclusion 2
        (nativeExternalCup X Y 1 1 (TensorProduct.map LinearMap.id u z)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | tmul x y =>
    simp only [complexify_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.baseChange_tmul,
      complexExternal_tmul, complexification, singularCohomologyComplexification_tmul, one_smul]
    let P := nativeProduct X Y
    let f := nativeProductFst X Y
    let g := nativeProductSnd X Y
    have hx := ConcreteCategory.congr_hom (P.rationalCohomologyInclusion_pullback f 1) x
    have hy := ConcreteCategory.congr_hom (P.rationalCohomologyInclusion_pullback g 1) (u y)
    have hc := OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup.Constructions.rationalToComplex_cup
      (analytic P) 1 1 (P.rationalBettiPullback f 1 x) (P.rationalBettiPullback g 1 (u y))
    change P.rationalCohomologyInclusion 2 _ =
      singularCohomologyCup (R := ℂ) (analytic P) 1 1
        (P.rationalCohomologyInclusion 1 (P.rationalBettiPullback f 1 x))
        (P.rationalCohomologyInclusion 1 (P.rationalBettiPullback g 1 (u y))) at hc
    change singularCohomologyCup (R := ℂ) (analytic P) 1 1
        (P.complexBettiPullback f 1 (X.rationalCohomologyInclusion 1 x))
        (P.complexBettiPullback g 1 (Y.rationalCohomologyInclusion 1 (u y))) = _
    exact (congrArg₂ (fun a b => singularCohomologyCup (R := ℂ) (analytic P) 1 1 a b) hx hy).symm.trans hc.symm

/-- A weight-one Hodge map sends the second leg of the inverse polarization
to an actual divisor class on the projective product. -/
theorem exists_divisor_of_weightOne_map_of_alternating (X Y : Variety)
    (H : WeightOneHodgeStructure (H₁ X)) (J : WeightOneHodgeStructure (H₁ Y))
    (hH : IsCanonicalH1 X H) (hJ : IsCanonicalH1 Y J)
    (Q : LinearMap.BilinForm ℚ (H₁ X)) (hQ : Q.IsAlt) (hND : Q.Nondegenerate)
    (hIso : ∀ x ∈ H.holomorphic, ∀ y ∈ H.holomorphic, Q.baseChange ℂ x y = 0)
    (u : H₁ X →ₗ[ℚ] H₁ Y) (hu : IsHodgeMap H J u) :
    let : FiniteDimensional ℚ (H₁ X) := H.finiteDimensional
    ∃ D : RationalDimensionCycle (nativeProduct X Y) 1,
      (nativeProduct X Y).rationalCycleClass 1 D = nativeExternalCup X Y 1 1
        (TensorProduct.map LinearMap.id u (inverseTensor Q hND)) := by
  dsimp only
  let : FiniteDimensional ℚ (H₁ X) := H.finiteDimensional
  let S := nativeProduct X Y
  let t := inverseTensor Q hND
  let e := (complexExternal X Y).comp (TensorProduct.map LinearMap.id (u.baseChange ℂ))
  have he : mixedSpan H ≤ (S.pureBettiSubspace 1 1).comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hxy, rfl⟩
    change complexExternal X Y (TensorProduct.map LinearMap.id (u.baseChange ℂ) (x ⊗ₜ[ℂ] y)) ∈
      S.pureBettiSubspace 1 1
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    apply complexExternal_tmul_pure X Y H J hH hJ
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hu.map_antiholomorphic hy⟩
    · exact Or.inr ⟨hx, hu _ hy⟩
  have hz : S.IsRationalHodgeClass 1 (nativeExternalCup X Y 1 1 (TensorProduct.map LinearMap.id u t)) := by
    change S.rationalCohomologyInclusion 2 _ ∈ S.pureBettiSubspace 1 1
    rw [← complexExternal_rational]
    exact he (inverseTensor_complexify_mem_mixedSpan_of_alternating H Q hQ hND hIso)
  obtain ⟨D, hD⟩ := HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional _ _ hz
  refine ⟨D, ?_⟩
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  exact hD

theorem exists_divisor_of_weightOne_map (X Y : Variety)
    (H : WeightOneHodgeStructure (H₁ X)) (J : WeightOneHodgeStructure (H₁ Y))
    (hH : IsCanonicalH1 X H) (hJ : IsCanonicalH1 Y J)
    (P : CM.Polarization.WeightOnePolarization H) (u : H₁ X →ₗ[ℚ] H₁ Y) (hu : IsHodgeMap H J u) :
    let : FiniteDimensional ℚ (H₁ X) := H.finiteDimensional
    ∃ D : RationalDimensionCycle (nativeProduct X Y) 1,
      (nativeProduct X Y).rationalCycleClass 1 D = nativeExternalCup X Y 1 1
        (TensorProduct.map LinearMap.id u (inverseTensor P.form P.nondegenerate)) :=
  exists_divisor_of_weightOne_map_of_alternating X Y H J hH hJ P.form P.alternating
    P.nondegenerate P.holomorphic_isotropic u hu

#print axioms exists_divisor_of_weightOne_map

end

end Mumford.Betti

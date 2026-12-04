import MumfordUpstream.CurveTransposeHodgeOnSubspace
import MumfordUpstream.WeightOneFiniteProduct
import MumfordUpstream.SupportedHodgeMapExtension
import MumfordUpstream.ProjectiveAnalyticConnected

/-! # An actual kernel from any detecting family of algebraic curve cycles -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Products.CupCohomology
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X A : Variety}

private abbrev canonicalProductH1 (C : I → Variety) : WeightOneHodgeStructure (CurveCohomology C) :=
  weightOneFiniteProduct fun i => canonicalH1 (C i)

private abbrev coefficients (X : Variety) (n : ℕ) :=
  singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) n

/-- Geometric `(3,2)` on the subspace is sufficient for the actual
transposed curve actions to preserve weight-one Hodge type. -/
theorem canonical_curveTranspose_isHodgeMap {U : Type*} [AddCommGroup U] [Module ℚ U]
    (Z : ∀ i, CurveCorrespondence (C i) X) (H : WeightOneHodgeStructure U)
    (r : U →ₗ[ℚ] X.rationalCohomology 5)
    (hPure : ∀ u ∈ H.holomorphic, coefficients X 5 (r.baseChange ℂ u) ∈ X.pureBettiSubspace 3 2) :
    IsHodgeMap H (canonicalProductH1 C) ((sumTranspose Z).comp r) := by
  intro u hu
  apply (weightOneFiniteProduct_mem_holomorphic (fun i => canonicalH1 (C i)) _).mpr
  intro i
  have hp : (LinearMap.proj i).comp (sumTranspose Z) = (Z i).transpose := rfl
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,← LinearMap.comp_assoc,hp,
    LinearMap.baseChange_comp,LinearMap.comp_apply]
  exact (Z i).transpose_mem_canonical_holomorphic (canonicalH1 (C i)) ⟨rfl,rfl⟩ _ (hPure u hu)

omit [DecidableEq I] in
private theorem rationalGradedCycleAction_sum (X A : Variety) (n : ℕ)
    (hS : 11 + n = 2 * (nativeProduct X A).complexDimension)
    (hA : 1 + n = 2 * A.complexDimension)
    (z : I → RationalDimensionCycle (nativeProduct X A) 3) (a : X.rationalCohomology 5) :
    rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA (∑ i, z i) a =
      ∑ i, rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA (z i) a := by
  let S := nativeProduct X A
  let f := nativeProductFst X A
  let g := nativeProductSnd X A
  let v := pullback f 5 a
  let L := pushforward g 11 1 n hS hA
  let Q := singularCohomologyCup (R := ℚ) (TopCat.of S.analyticSpace) 6 5
  change L (Q (S.rationalCycleClass 3 (∑ i, z i)) v) = ∑ i, L (Q (S.rationalCycleClass 3 (z i)) v)
  rw [map_sum,map_sum,LinearMap.sum_apply,map_sum]

private theorem exists_curveTranspose_kernel_of_canonical_product_map
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (u : CurveCohomology C →ₗ[ℚ] A.rationalCohomology 1)
    (hu : IsHodgeMap (canonicalProductH1 C) (canonicalH1 A) u)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct X A) 3,
      rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim,hX]; omega) hA z = u.comp (sumTranspose Z) := by
  let (i : I) : PathConnectedSpace (C i).analyticSpace := integralProjective_analyticPathConnected (C i)
  let : PathConnectedSpace X.analyticSpace := integralProjective_analyticPathConnected X
  let : PathConnectedSpace A.analyticSpace := integralProjective_analyticPathConnected A
  let one (i : I) := LinearMap.single ℚ (fun j => (C j).rationalCohomology 1) i
  have hU (i : I) : IsHodgeMap (canonicalH1 (C i)) (canonicalH1 A) (u.comp (one i)) :=
    hu.comp (weightOneFiniteProduct_single_isHodgeMap (fun j => canonicalH1 (C j)) i)
  choose D hD using fun i => exists_curveDivisorAction_of_canonical_weightOne_map (C i) A
    (Z i).curveDimension n hA (canonicalH1 (C i)) (canonicalH1 A) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (u.comp (one i)) (hU i)
  choose k hk using fun i => exists_curveTranspose_divisor_kernel (Z i) n hA (D i)
  refine ⟨∑ i, k i,?_⟩
  apply LinearMap.ext
  intro w
  have hS : 11 + n = 2 * (nativeProduct X A).complexDimension := by rw [nativeProduct_dim,hX]; omega
  change rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA
    (∑ i, k i) w = u ((sumTranspose Z) w)
  rw [rationalGradedCycleAction_sum]
  have he (i : I) : rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA
      (k i) w = u (one i ((Z i).transpose w)) := by
    rw [hk i,hD i]
    rfl
  simp only [he,← map_sum]
  congr 1
  exact LinearMap.sum_single_apply _ ((sumTranspose Z) w)

/-- The actual algebraic kernel agrees with the prescribed map on
the subspace detected by the transposed curves. -/
theorem exists_canonical_kernel_from_detecting_curve_correspondences
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (H : WeightOneHodgeStructure U) (r : U →ₗ[ℚ] X.rationalCohomology 5)
    (hPure : ∀ u ∈ H.holomorphic, coefficients X 5 (r.baseChange ℂ u) ∈ X.pureBettiSubspace 3 2)
    (hδ : Function.Injective ((sumTranspose Z).comp r))
    (f : U →ₗ[ℚ] A.rationalCohomology 1) (hf : IsHodgeMap H (canonicalH1 A) f)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct X A) 3,
      (rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim,hX]; omega) hA z).comp r = f := by
  let J := canonicalProductH1 C
  let P := finiteProductWeightOnePolarization (fun i => canonicalH1 (C i)) (fun i => canonicalH1Polarization (C i))
  obtain ⟨u,hu,he⟩ := exists_hodgeMap_extension_of_injective H J (canonicalH1 A) P
    ((sumTranspose Z).comp r) hδ (canonical_curveTranspose_isHodgeMap Z H r hPure) f hf
  obtain ⟨z,hz⟩ := exists_curveTranspose_kernel_of_canonical_product_map Z hX u hu n hA
  exact ⟨z,(congrArg (fun s => s.comp r) hz).trans ((LinearMap.comp_assoc _ _ _).trans he)⟩

#print axioms canonical_curveTranspose_isHodgeMap
#print axioms exists_canonical_kernel_from_detecting_curve_correspondences

end

end Mumford.Betti

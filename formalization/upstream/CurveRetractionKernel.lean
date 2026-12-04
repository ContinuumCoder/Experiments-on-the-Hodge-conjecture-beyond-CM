import MumfordUpstream.CurveRetraction
import MumfordUpstream.CurveDivisorAction
import MumfordUpstream.WeightOnePolarizationPullback

/-! # A genuine single kernel from the supported weight-one summand -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Products.CupCohomology
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X A : Variety}

omit [Fintype I] in
private theorem curveSingle_hodge (K : WeightOneHodgeStructure (CurveCohomology C))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic) (i : I) :
    IsHodgeMap (Kᵢ i) K (LinearMap.single ℚ (fun j => (C j).rationalCohomology 1) i) := by
  intro x hx
  apply (hTypes _).mpr
  intro j
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  by_cases h : j = i
  · subst j
    rw [LinearMap.proj_comp_single_same, LinearMap.baseChange_id, LinearMap.id_apply]
    exact hx
  · rw [LinearMap.proj_comp_single_ne ℚ (fun k => (C k).rationalCohomology 1) j i h,
      LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact (Kᵢ j).holomorphic.zero_mem

/-- The polarization on the direct sum restricts to the actual cup
pairing on each curve summand. -/
theorem exists_curve_summand_polarization
    (Z : ∀ i, CurveCorrespondence (C i) X)
    (K : WeightOneHodgeStructure (CurveCohomology C))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization K) (hPU : PU.form = curvePairing Z)
    (i : I) :
    ∃ P : CM.Polarization.WeightOnePolarization (Kᵢ i),
      P.form = pairingLinear (C i) 1 1 (by simp [(Z i).curveDimension]) := by
  let one := LinearMap.single ℚ (fun j => (C j).rationalCohomology 1) i
  have hOne : Function.Injective one := by
    intro x y h
    have h' := congrArg (fun t : CurveCohomology C => t i) h
    simpa only [one, LinearMap.single_apply, Pi.single_eq_same] using h'
  let P := weightOnePolarizationPullback (Kᵢ i) K PU one hOne
    (curveSingle_hodge K Kᵢ hTypes i)
  refine ⟨P,?_⟩
  change PU.form.compl₁₂ one one = _
  rw [hPU]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [curvePairing, LinearMap.compl₁₂_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    one, LinearMap.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply]
  · simp

omit [DecidableEq I] in
private theorem rationalGradedCycleAction_sum (X A : Variety) (n : ℕ)
    (hS : 11 + n = 2 * (nativeProduct X A).complexDimension) (hA : 1 + n = 2 * A.complexDimension)
    (z : I → RationalDimensionCycle (nativeProduct X A) 3) (a : X.rationalCohomology 5) :
    rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA (∑ i, z i) a =
      ∑ i, rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA (z i) a := by
  let S := nativeProduct X A
  let f := nativeProductFst X A
  let g := nativeProductSnd X A
  let v := pullback f 5 a
  let L := pushforward g 11 1 n hS hA
  let C := singularCohomologyCup (R := ℚ) (TopCat.of S.analyticSpace) 6 5
  change L (C (S.rationalCycleClass 3 (∑ i, z i)) v) =
    ∑ i, L (C (S.rationalCycleClass 3 (z i)) v)
  rw [map_sum, map_sum, LinearMap.sum_apply, map_sum]

/-- Compose any weight-one Hodge map on the sum of the curve cohomologies
with the actual transposes of the given curve correspondences. -/
theorem exists_curveTranspose_kernel_of_hodgeMap [∀ i, PathConnectedSpace (C i).analyticSpace]
    [PathConnectedSpace X.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (K : WeightOneHodgeStructure (CurveCohomology C))
    (J : WeightOneHodgeStructure (A.rationalCohomology 1))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Kᵢ i)) (hJ : IsCanonicalH1 A J)
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization K) (hPU : PU.form = curvePairing Z)
    (u : CurveCohomology C →ₗ[ℚ] A.rationalCohomology 1) (hu : IsHodgeMap K J u)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct X A) 3,
      rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, hX]; omega) hA z = u.comp (sumTranspose Z) := by
  let one (i : I) := LinearMap.single ℚ (fun j => (C j).rationalCohomology 1) i
  choose Pᵢ hPᵢ using exists_curve_summand_polarization Z K Kᵢ hTypes PU hPU
  have hw₁ (i : I) : IsHodgeMap (Kᵢ i) J (u.comp (one i)) :=
    hu.comp (curveSingle_hodge K Kᵢ hTypes i)
  choose D hD using fun i => exists_curveDivisorAction_of_weightOne_map (C i) A (Z i).curveDimension n hA
    (Kᵢ i) J (hcanonical i) hJ (Pᵢ i) (hPᵢ i) (u.comp (one i)) (hw₁ i)
  choose k hk using fun i => exists_curveTranspose_divisor_kernel (Z i) n hA (D i)
  refine ⟨∑ i, k i, ?_⟩
  apply LinearMap.ext
  intro w
  have hS : 11 + n = 2 * (nativeProduct X A).complexDimension := by rw [nativeProduct_dim, hX]; omega
  change rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA
    (∑ i, k i) w = u ((sumTranspose Z) w)
  rw [rationalGradedCycleAction_sum]
  have h (i : I) : rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n hS hA
      (k i) w = u (one i ((Z i).transpose w)) := by
    rw [hk i, hD i]
    rfl
  simp only [h, ← map_sum]
  congr 1
  exact LinearMap.sum_single_apply _ ((sumTranspose Z) w)

#print axioms exists_curveTranspose_kernel_of_hodgeMap

/-- The supported curve generation and its polarized adjoint produce a
single actual degree-five-to-degree-one correspondence from the fivefold.
Its restriction to the supported summand is any prescribed weight-one
Hodge map, including a coordinate of the Mumford period summand. -/
theorem exists_supported_weightOne_kernel [∀ i, PathConnectedSpace (C i).analyticSpace]
    [PathConnectedSpace X.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (W : Submodule ℚ (X.rationalCohomology 5)) (hW : ∀ a, sumForward Z a ∈ W)
    (hgen : Function.Surjective ((sumForward Z).codRestrict W hW))
    (H : WeightOneHodgeStructure W) (K : WeightOneHodgeStructure (CurveCohomology C))
    (J : WeightOneHodgeStructure (A.rationalCohomology 1))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Kᵢ i)) (hJ : IsCanonicalH1 A J)
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PW : CM.Polarization.WeightOnePolarization H) (PU : CM.Polarization.WeightOnePolarization K)
    (hPW : PW.form = (pairingLinear X 5 5 (by simp [hX])).compl₁₂ W.subtype W.subtype)
    (hPU : PU.form = curvePairing Z)
    (hΓ : IsHodgeMap K H ((sumForward Z).codRestrict W hW))
    (u : W →ₗ[ℚ] A.rationalCohomology 1) (hu : IsHodgeMap H J u)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct X A) 3,
      (rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, hX]; omega) hA z).comp W.subtype = u := by
  let Γ := (sumForward Z).codRestrict W hW
  let Δ := (sumTranspose Z).comp W.subtype
  have hΔ : IsHodgeMap H K Δ := by
    apply isHodgeMap_of_polarization_adjoint K H PU PW Γ Δ hΓ
    intro w v
    rw [hPW, hPU]
    exact sum_adjoint Z hX w v
  obtain ⟨P, hP, _⟩ := polarizedCurveCorrespondences_polynomialSection Z hX W hW hgen H K PW PU hPW hPU hΓ
  let T := Polynomial.aeval (Γ.comp Δ) P
  have hT : IsHodgeMap H H T := isHodgeMap_polynomial H (Γ.comp Δ) (hΓ.comp hΔ) P
  have hRight : (Γ.comp Δ).comp T = LinearMap.id := hP
  have hComm : Commute (Γ.comp Δ) T := by
    simpa only [Polynomial.aeval_X] using (Commute.all (Polynomial.X : Polynomial ℚ) P).map
      (Polynomial.aeval (Γ.comp Δ))
  have hLeft : T.comp (Γ.comp Δ) = LinearMap.id := hComm.eq.symm.trans hRight
  let v := u.comp (T.comp Γ)
  have hv : IsHodgeMap K J v := hu.comp (hT.comp hΓ)
  obtain ⟨z,hz⟩ := exists_curveTranspose_kernel_of_hodgeMap Z hX K J Kᵢ hcanonical hJ hTypes PU hPU v hv n hA
  refine ⟨z,?_⟩
  rw [hz]
  apply LinearMap.ext
  intro w
  change u (T (Γ (Δ w))) = u w
  rw [show T (Γ (Δ w)) = w from DFunLike.congr_fun hLeft w]

#print axioms exists_supported_weightOne_kernel

end

end Mumford.Betti

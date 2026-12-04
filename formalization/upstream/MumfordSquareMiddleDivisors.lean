import MumfordUpstream.MumfordSquareMiddleInvariants
import MumfordUpstream.MumfordSquareRationalGauge
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup
import OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity

/-! The two divisor products in the actual middle component of the square. -/

namespace Mumford.MumfordSquare

open CategoryTheory Module OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductCohomology
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorAction)
open Mumford.ExteriorTensor Mumford.ExteriorInvariants Mumford.BalancedInvariants
open Mumford.GeometricCorrespondences Mumford.HodgeCircle Mumford.ActualDivisorSquare
open Mumford.ExternalCupKoszul
open Products.CupCohomology Cohomology.Singular.Functor
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- Divisor products that lie in the middle rational Hodge subspace. -/
def squareMiddleDivisorProducts (A : AbelianVariety) : Submodule ℚ (squareMiddleHodgeClasses A) :=
  (squareDivisorProducts A).comap (squareMiddleHodgeClasses A).subtype

private theorem two_hodge_cup_is_hodge (A : AbelianVariety) (x y : (square A).rationalCohomology 2)
    (hx : (square A).IsRationalHodgeClass 1 x) (hy : (square A).IsRationalHodgeClass 1 y) :
    (square A).IsRationalHodgeClass 2 (evenCup (square A) 1 1 x y) := by
  let V := square A
  let T := Betti.Scheme.schemePointSpace V.toOver
  have h := Kunneth.ProjectiveCupPurity.Constructions.projectiveCup_mem_pure V 1 1 1 1
    (V.rationalCohomologyInclusion 2 x) (V.rationalCohomologyInclusion 2 y) hx hy
  change singularCohomologyCup (R := ℂ) T 2 2 (V.rationalCohomologyInclusion 2 x) (V.rationalCohomologyInclusion 2 y) ∈
    V.pureBettiSubspace 2 2 at h
  change V.rationalCohomologyInclusion 4 (singularCohomologyCup T 2 2 x y) ∈ V.pureBettiSubspace 2 2
  rw [show V.rationalCohomologyInclusion 4 (singularCohomologyCup T 2 2 x y) =
    singularCohomologyCup (R := ℂ) T 2 2 (V.rationalCohomologyInclusion 2 x) (V.rationalCohomologyInclusion 2 y) from
    ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction.rationalToComplexCohomology_cup T 2 2 x y]
  exact h

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)
private abbrev first (A : AbelianVariety) : X A ⟶ P A := TopCat.prodFst
private abbrev second (A : AbelianVariety) : X A ⟶ P A := TopCat.prodSnd

private theorem pullback_injective (A : AbelianVariety) : Function.Injective (squarePairPullback A 4) := by
  let I := nativeSquarePointIso A
  let g := (singularCohomologyPullback (ModuleCat.of ℚ ℚ) I.inv 4).hom
  apply Function.LeftInverse.injective (g := g)
  intro z
  change singularCohomologyPullback (ModuleCat.of ℚ ℚ) I.inv 4
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) I.hom 4 z) = z
  rw [singularCohomology_comp_apply, Iso.inv_hom_id, singularCohomologyPullback_id]
  rfl

private theorem pairPullback_external22 (A : AbelianVariety)
    (z : A.variety.rationalCohomology 2 ⊗[ℚ] A.variety.rationalCohomology 2) :
    squarePairPullback A 4 (nativeSquareExternal22 A z) = externalCup (first A) (second A) 2 2 z := by
  let I := nativeSquarePointIso A
  change singularCohomologyPullback (ModuleCat.of ℚ ℚ) I.hom 4
    (singularCohomologyPullback (ModuleCat.of ℚ ℚ) I.inv 4 (externalCup (first A) (second A) 2 2 z)) = _
  rw [singularCohomology_comp_apply, Iso.hom_inv_id, singularCohomologyPullback_id]
  rfl

private theorem axisCup_mem_middle (A : AbelianVariety) (p : A.variety.rationalCohomology 2)
    (l r : (square A).rationalCohomology 2)
    (hl : squarePairPullback A 2 l = singularCohomologyPullback (ModuleCat.of ℚ ℚ) (first A) 2 p)
    (hr : squarePairPullback A 2 r = singularCohomologyPullback (ModuleCat.of ℚ ℚ) (second A) 2 p) :
    evenCup (square A) 1 1 l r ∈ (nativeSquareExternal22 A).range := by
  refine ⟨p ⊗ₜ[ℚ] p, pullback_injective A ?_⟩
  rw [pairPullback_external22, squarePairPullback_evenCup, hl, hr, externalCup_tmul]

private theorem cup_two_mixed_mem_range (A : AbelianVariety)
    (u v : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1) :
    singularCohomologyCup (X A) 2 2 (externalCup (first A) (second A) 1 1 u) (externalCup (first A) (second A) 1 1 v) ∈
      (externalCup (first A) (second A) 2 2).range := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ hu hw
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
    | tmul c d =>
      rw [cup_external_11_mul_external_11]
      exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)

private theorem mixedCup_mem_middle (A : AbelianVariety)
    (m : A.variety.rationalCohomology 1 ⊗[ℚ] A.variety.rationalCohomology 1) (c : (square A).rationalCohomology 2)
    (hc : squarePairPullback A 2 c = externalCup (first A) (second A) 1 1 m) :
    evenCup (square A) 1 1 c c ∈ (nativeSquareExternal22 A).range := by
  obtain ⟨z, hz⟩ := cup_two_mixed_mem_range A m m
  refine ⟨z, pullback_injective A ?_⟩
  rwa [pairPullback_external22, squarePairPullback_evenCup, hc]

variable (K : Type*) [Field K] [Algebra ℚ K] [CharZero K]

private theorem two_normalized_projectors_independent (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) :
    LinearIndependent K (![α • (trivialExteriorProjector : FourfoldMatrix K),
      β • ((gramMatrix : FourfoldMatrix K) * exteriorProjector)] : Fin 2 → FourfoldMatrix K) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have hm : (d 0 * α) • (trivialExteriorProjector : FourfoldMatrix K) +
      (d 1 * β) • ((gramMatrix : FourfoldMatrix K) * exteriorProjector) = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_smul] using hd
  have he := exteriorBilinearComparison_injective (K := K) (a₁ :=
    (d 0 * α) • Mumford.Contractions.extendCoefficients Mumford.Contractions.trivialProjector +
    (d 1 * β) • Mumford.Contractions.extendCoefficients Mumford.Contractions.exteriorProjection) (a₂ := 0) (by
      change (gramMatrix : FourfoldMatrix K) * reindexExterior _ = (gramMatrix : FourfoldMatrix K) * reindexExterior 0
      rw [divisorProjector_to_bilinear, hm,
        show reindexExterior (0 : Mumford.ExceptionalComparison.SplitMatrix K) = 0 from reindexExteriorLinear.map_zero,
        mul_zero])
  have hc := Mumford.Contractions.divisor_projectors_relation (d 0 * α) (d 1 * β) he
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc.1).resolve_right hα
  · exact (mul_eq_zero.mp hc.2).resolve_right hβ

/-- The products of the axis polarization classes and the square of the
mixed Poincaré class give two independent native middle divisor products. -/
theorem squareMiddle_divisors_finrank_ge_two (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {H : HodgeOne A} (C : CupComparison A H) {ι : Type} [Fintype ι] [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, extendCoefficients k _ (factorAction b M x) = S (extendCoefficients k _ x)) ∧
        S ∈ rationalAlgebraicHodgeGroup H b₀)
    (p : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 p) (hp₀ : p ≠ 0) :
    2 ≤ Module.finrank ℚ (squareMiddleDivisorProducts A) := by
  obtain ⟨T, l, c, r, hT, hm, hl, hc, hr, hlH, hcH, hrH⟩ := square_polarization_classes A C b₀ p hp hp₀
  obtain ⟨a, ha⟩ := polarizationCoordinates_of_splitAction K k A C b₀ b hgroup p hp
  have ha₀ : a ≠ 0 := by
    have ⟨_, hn, _, _⟩ := native_mixed_polarization_normalization_of_coordinates A C b₀ b p hp hp₀ a ha
    intro hz
    apply hn
    simp [hz]
  let D := squareMiddleDivisorProducts A
  let U := squareMiddleHodgeClasses A
  let : FiniteDimensional ℚ ((square A).rationalCohomology 4) :=
    Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite (square A) 4
  let x := evenCup (square A) 1 1 l r
  let y := evenCup (square A) 1 1 c c
  have hxU : x ∈ U := ⟨((square A).mem_rationalHodgeClasses 2 _).mpr (two_hodge_cup_is_hodge A l r hlH hrH),
    axisCup_mem_middle A p l r hl hr⟩
  have hyU : y ∈ U := ⟨((square A).mem_rationalHodgeClasses 2 _).mpr (two_hodge_cup_is_hodge A c c hcH hcH),
    mixedCup_mem_middle A _ c hc⟩
  let x' : D := ⟨⟨x, hxU⟩, Submodule.subset_span ⟨l, r, hlH, hrH, rfl⟩⟩
  let y' : D := ⟨⟨y, hyU⟩, Submodule.subset_span ⟨c, c, hcH, hcH, rfl⟩⟩
  let m := ∑ i, ∑ j, T i j • (b₀ i ⊗ₜ[ℚ] b₀ j - b₀ j ⊗ₜ[ℚ] b₀ i)
  let F := squareBilinearCoordinates K A C b₀ b
  let f := ((F.restrictScalars ℚ).comp (TensorProduct.mk ℚ K _ 1)).comp (U.subtype.comp D.subtype)
  have haxis : f x' = (8 * a ^ 2) • trivialExteriorProjector := by
    change F ((1 : K) ⊗ₜ[ℚ] x) = _
    unfold F squareBilinearCoordinates
    simp only [LinearMap.comp_apply]
    rw [actualAxisDivisorProduct_matrix K A C b₀ b p l r hl hr, ha, polarizationVector_rankOne]
  have hmixed : f y' = (-((2 * a) ^ 2)) • ((gramMatrix : FourfoldMatrix K) * exteriorProjector) := by
    change F ((1 : K) ⊗ₜ[ℚ] y) = _
    unfold F squareBilinearCoordinates
    simp only [LinearMap.comp_apply]
    rw [actualMixedDivisorSquare_matrix K A C b₀ b m c hc (2 * a)
      (skewCupTable_productPolarization K A C b₀ b p T hT a ha), neg_smul]
  have hLin := two_normalized_projectors_independent K (8 * a ^ 2) (-((2 * a) ^ 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ha₀)) (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero two_ne_zero ha₀)))
  let w : Fin 2 → D := ![x', y']
  have hw : LinearIndependent ℚ w := by
    apply LinearIndependent.of_comp f
    have hEq : f ∘ w = ![(8 * a ^ 2) • (trivialExteriorProjector : FourfoldMatrix K),
      (-((2 * a) ^ 2)) • ((gramMatrix : FourfoldMatrix K) * exteriorProjector)] := by
      funext j
      fin_cases j
      · exact haxis
      · exact hmixed
    rw [hEq]
    exact hLin.restrict_scalars' ℚ
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

#print axioms squareMiddle_divisors_finrank_ge_two

end

end Mumford.MumfordSquare

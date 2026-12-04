import MumfordUpstream.MumfordSquareDivisorMatrices
import MumfordUpstream.PoincareMixedClass
import Mumford.ExteriorPolarizationComparison

/-! # The polarization pullbacks and the Poincaré class on the square -/

namespace Mumford.MumfordSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ProductCohomology
open Cohomology.Singular.Functor Products.CupCohomology
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorAction)
open Mumford.ExteriorTensor Mumford.ExteriorInvariants Mumford.BalancedInvariants
open Mumford.ActualDivisorSquare Mumford.HodgeCircle
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option maxHeartbeats 900000

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)

/-- The three geometric classes are defined by the scheme projections
and the addition map. Their Künneth comparisons and Hodge types hold in
the actual Betti cohomology of the square. -/
theorem square_polarization_classes (A : AbelianVariety)
    {idx : Type} [Fintype idx] {H : HodgeOne A} (C : CupComparison A H)
    (b : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (pclass : A.variety.rationalCohomology 2) (hpclass : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0) :
    ∃ T : idx → idx → ℚ, ∃ l c r : (square A).rationalCohomology 2,
      pclass = (∑ i, ∑ j, T i j • singularCohomologyCup (P A) 1 1 (b i) (b j)) ∧
      let m := ∑ i, ∑ j, T i j • (b i ⊗ₜ[ℚ] b j - b j ⊗ₜ[ℚ] b i)
      m ≠ 0 ∧
      squarePairPullback A 2 l = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
        (TopCat.prodFst : X A ⟶ P A) 2 pclass ∧
      squarePairPullback A 2 c = externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 1 1 m ∧
      squarePairPullback A 2 r = singularCohomologyPullback (ModuleCat.of ℚ ℚ)
        (TopCat.prodSnd : X A ⟶ P A) 2 pclass ∧
      (square A).IsRationalHodgeClass 1 l ∧ (square A).IsRationalHodgeClass 1 c ∧
      (square A).IsRationalHodgeClass 1 r := by
  obtain ⟨T, hT⟩ := PoincareMixedClass.exists_degreeTwo_cup_table A C b pclass
  let f : (square A).toOver ⟶ A.variety.toOver := fst A.toOver A.toOver
  let g : (square A).toOver ⟶ A.variety.toOver := snd A.toOver A.toOver
  let s : (square A).toOver ⟶ A.variety.toOver := MonObj.mul (X := A.toOver)
  let l := evenPullback (X := square A) (Y := A.variety) f 1 pclass
  let r := evenPullback (X := square A) (Y := A.variety) g 1 pclass
  let u := evenPullback (X := square A) (Y := A.variety) s 1 pclass
  have hl : (square A).IsRationalHodgeClass 1 l := IntegralProjectiveVariety.isRationalHodgeClass_pullback f 1 hpclass
  have hr : (square A).IsRationalHodgeClass 1 r := IntegralProjectiveVariety.isRationalHodgeClass_pullback g 1 hpclass
  have hu : (square A).IsRationalHodgeClass 1 u := IntegralProjectiveVariety.isRationalHodgeClass_pullback s 1 hpclass
  have hc : (square A).IsRationalHodgeClass 1 (u - l - r) := by
    have hm := (square A).mem_rationalHodgeClasses 1
    exact (hm _).mp (((square A).rationalHodgeClasses 1).sub_mem
      (((square A).rationalHodgeClasses 1).sub_mem ((hm _).mpr hu) ((hm _).mpr hl)) ((hm _).mpr hr))
  refine ⟨T, l, u - l - r, r, hT, PoincareMixedClass.skew_table_ne_zero A b T pclass hne hT,
    nativeProductCohomologyPullback_fst A A pclass, ?_, nativeProductCohomologyPullback_snd A A pclass, hl, hc, hr⟩
  rw [map_sub, map_sub]
  have hlp := nativeProductCohomologyPullback_fst A A pclass
  have hrp := nativeProductCohomologyPullback_snd A A pclass
  have hup := nativeProductCohomologyPullback_mul A pclass
  change squarePairPullback A 2 l = _ at hlp
  change squarePairPullback A 2 r = _ at hrp
  change squarePairPullback A 2 u = _ at hup
  rw [hup, hlp, hrp]
  exact PoincareMixedClass.mixedDifference_eq_external_skew_table A b T pclass hT

#print axioms square_polarization_classes

variable (K : Type*) [Field K] [Algebra ℚ K] [CharZero K]

/-- Coordinates of the actual middle Künneth component in the product
of the two exterior-square bases. -/
def squareBilinearCoordinates (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) :
    (K ⊗[ℚ] (square A).rationalCohomology 4) →ₗ[K] FourfoldMatrix K :=
  let L := (abelianScalarExterior (K := K) C 2 b₀).symm.toLinearMap
  (MixedDivisorSquare.exteriorPairMatrix b).comp ((TensorProduct.map L L).comp (squareKunneth22OverField K A))

theorem squareBilinearCoordinates_projector22 (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) (z : K ⊗[ℚ] (square A).rationalCohomology 4) :
    squareBilinearCoordinates K A C b₀ b ((nativeSquareProjector22 A).baseChange K z) =
      squareBilinearCoordinates K A C b₀ b z := by
  have h : (nativeSquareKunneth22 A).comp (nativeSquareExternal22 A) = LinearMap.id :=
    LinearMap.ext (nativeSquareKunneth22_external A)
  have hK := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hK
  have hm := LinearMap.congr_fun hK ((nativeSquareKunneth22 A).baseChange K z)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hm
  simp only [squareBilinearCoordinates, squareKunneth22OverField, nativeSquareProjector22,
    LinearMap.comp_apply, LinearMap.baseChange_comp, hm]

/-- The bilinear comparison loses no classes inside the middle Künneth
component of the actual scheme product. -/
theorem squareBilinearCoordinates_injOn_middle (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A)) :
    Set.InjOn (squareBilinearCoordinates K A C b₀ b) ((nativeSquareExternal22 A).baseChange K).range := by
  let L := (abelianScalarExterior (K := K) C 2 b₀).symm
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology 2) (A.variety.rationalCohomology 2)
  let J := (nativeSquareExternal22 A).baseChange K
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hD (v) : squareKunneth22OverField K A (J v) = D v := by
    have hi : J v = squareExternal22OverField K A (D v) := by
      simp only [J, D, squareExternal22OverField, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    rw [hi, squareKunneth22OverField_external]
  change MixedDivisorSquare.exteriorPairMatrix b (TensorProduct.map L.toLinearMap L.toLinearMap
    (squareKunneth22OverField K A (J x))) = _ at hxy
  change _ = MixedDivisorSquare.exteriorPairMatrix b (TensorProduct.map L.toLinearMap L.toLinearMap
    (squareKunneth22OverField K A (J y))) at hxy
  rw [hD, hD] at hxy
  apply congrArg J
  apply D.injective
  apply (TensorProduct.congr L L).injective
  exact MixedDivisorSquare.exteriorPairMatrix_injective b hxy

/-- Every product of two rational divisor classes on the actual abelian
square has, in its middle component, a matrix in the span of the trivial
and exterior projectors after pairing with the product polarization. -/
theorem square_divisor_products_bilinear (e : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {idx : Type} [Fintype idx] [LinearOrder idx] {H : HodgeOne A}
    (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, extendCoefficients e _ (factorAction b M x) = S (extendCoefficients e _ x)) ∧
        S ∈ rationalAlgebraicHodgeGroup H b₀)
    (hdim : Module.finrank ℚ ((square A).rationalHodgeClasses 1) ≤ 3)
    (pclass : A.variety.rationalCohomology 2) (hpclass : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (z : (square A).rationalCohomology 4) (hz : z ∈ squareDivisorProducts A) :
    ∃ u v : K, squareBilinearCoordinates K A C b₀ b ((1 : K) ⊗ₜ[ℚ] z) =
      u • trivialExteriorProjector + v • ((gramMatrix : FourfoldMatrix K) * exteriorProjector) := by
  obtain ⟨T, l, c, r, hT, hm, hl, hc, hr, hlH, hcH, hrH⟩ := square_polarization_classes A C b₀ pclass hpclass hne
  let m := ∑ i, ∑ j, T i j • (b₀ i ⊗ₜ[ℚ] b₀ j - b₀ j ⊗ₜ[ℚ] b₀ i)
  let f := squareBilinearCoordinates K A C b₀ b
  let D := Submodule.span K ({trivialExteriorProjector, (gramMatrix : FourfoldMatrix K) * exteriorProjector} : Set _)
  obtain ⟨a, ha⟩ := polarizationCoordinates_of_splitAction K e A C b₀ b hgroup pclass hpclass
  have haxes : f ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 l r) = (8 * a ^ 2) • trivialExteriorProjector := by
    unfold f squareBilinearCoordinates
    simp only [LinearMap.comp_apply]
    rw [actualAxisDivisorProduct_matrix K A C b₀ b pclass l r hl hr]
    rw [ha, polarizationVector_rankOne]
  have hmixed : f ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 c c) =
      -((2 * a) ^ 2 • ((gramMatrix : FourfoldMatrix K) * exteriorProjector)) := by
    unfold f squareBilinearCoordinates
    simp only [LinearMap.comp_apply]
    exact actualMixedDivisorSquare_matrix K A C b₀ b m c hc (2 * a)
      (skewCupTable_productPolarization K A C b₀ b pclass T hT a ha)
  have haxes' : (1 : K) ⊗ₜ[ℚ] nativeSquareExternal22 A (pclass ⊗ₜ[ℚ] pclass) =
      (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 l r) := by
    rw [LinearMap.baseChange_tmul, nativeSquareProjector22, LinearMap.comp_apply]
    change _ = (1 : K) ⊗ₜ[ℚ] nativeSquareExternal22 A (abelianKunnethProjection22 A
      (squarePairPullback A 4 (evenCup (square A) 1 1 l r)))
    rw [squarePairPullback_evenCup, hl, hr, abelianKunnethProjection22,
      SquareDivisorKunneth.projection22_left_right]
  have h₀ : (trivialExteriorProjector : FourfoldMatrix K) ∈ D := Submodule.subset_span (by simp)
  have h₁ : (gramMatrix : FourfoldMatrix K) * exteriorProjector ∈ D := Submodule.subset_span (by simp)
  have hs := square_hodgeTwo_mem_span_of_finrank_le A hdim pclass hne m hm l c r hl hc hr hlH hcH hrH
  have hd := projected_squareDivisorProducts_of_two_classes A pclass m l c r hl hc hr hs (D.comap f)
    (by
      change f ((1 : K) ⊗ₜ[ℚ] nativeSquareExternal22 A (pclass ⊗ₜ[ℚ] pclass)) ∈ D
      rw [haxes', squareBilinearCoordinates_projector22, haxes]
      exact D.smul_mem _ h₀)
    (by
      change f ((nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] evenCup (square A) 1 1 c c)) ∈ D
      rw [squareBilinearCoordinates_projector22, hmixed]
      exact D.neg_mem (D.smul_mem _ h₁)) z hz
  have hd' : f ((1 : K) ⊗ₜ[ℚ] z) ∈ D := by
    change f ((nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] z)) ∈ D at hd
    rwa [squareBilinearCoordinates_projector22] at hd
  change f ((1 : K) ⊗ₜ[ℚ] z) ∈ Submodule.span K
    ({trivialExteriorProjector, (gramMatrix : FourfoldMatrix K) * exteriorProjector} : Set _) at hd'
  rw [Submodule.mem_span_pair] at hd'
  obtain ⟨u, v, huv⟩ := hd'
  exact ⟨u, v, huv.symm⟩

#print axioms squareBilinearCoordinates_projector22
#print axioms squareBilinearCoordinates_injOn_middle
#print axioms square_divisor_products_bilinear

end

end Mumford.MumfordSquare

import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Kaehler.Polynomial
import MumfordUpstream.CubicProjectiveKoszul

/-! # The Euler map in affine projective coordinates -/

namespace MumfordUpstream.CubicProjectiveEulerCharts

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicProjectiveKoszul
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ChartPolynomial (i : Fin 5) := MvPolynomial {j : Fin 5 // j ≠ i} ℂ
abbrev ChartIndex (i : Fin 5) := {j : Fin 5 // j ≠ i}

def normalizedCoordinate (i j : Fin 5) : ChartPolynomial i :=
  if h : j = i then 1 else X ⟨j, h⟩

@[simp] theorem normalizedCoordinate_self (i : Fin 5) : normalizedCoordinate i i = 1 := by
  simp [normalizedCoordinate]

@[simp] theorem normalizedCoordinate_ne (i : Fin 5) (j : {j : Fin 5 // j ≠ i}) :
    normalizedCoordinate i j = X j := by
  simp [normalizedCoordinate, j.property]

/-- Evaluation on the coordinate ratios identifies the actual standard-chart
coordinate ring with the polynomial ring on the remaining coordinates. -/
def chartPolynomialEquiv (i : Fin 5) : Γ(projectiveFourSpace, chart i) ≃+* ChartPolynomial i :=
  (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin 5) ℂ) (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos).commRingCatIsoToRingEquiv.symm.trans
      (SpaceChart.MvPolynomial.chartRingEquiv ℂ i)

theorem chartPolynomialEquiv_equation (i j : Fin 5) :
    chartPolynomialEquiv i (CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j) =
      normalizedCoordinate i j := by
  by_cases h : j = i
  · subst j
    simp
  · rw [CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation_of_ne i j h]
    change SpaceChart.MvPolynomial.chartRingEquiv ℂ i
      (((Proj.basicOpenIsoAway (homogeneousSubmodule (Fin 5) ℂ) (X i)
        (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos).commRingCatIsoToRingEquiv).symm
        (((Proj.basicOpenIsoAway (homogeneousSubmodule (Fin 5) ℂ) (X i)
          (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos).commRingCatIsoToRingEquiv)
          (SpaceChart.MvPolynomial.awayVar ℂ i ⟨j, h⟩))) = _
    rw [RingEquiv.symm_apply_apply, SpaceChart.MvPolynomial.chartRingEquiv_apply_awayVar]
    simp [normalizedCoordinate, h]

/-- A free vector in the Euler presentation induces a derivation of the chart.
Its action on `X_j / X_i` is `v_j - (X_j / X_i) v_i`. -/
def chartEulerDerivation (i : Fin 5) :
    (Fin 5 → ChartPolynomial i) →ₗ[ChartPolynomial i]
      Derivation ℂ (ChartPolynomial i) (ChartPolynomial i) where
  toFun v := mkDerivation ℂ (fun j => v j - X j * v i)
  map_add' v w := by
    apply MvPolynomial.derivation_ext
    intro j
    simp only [mkDerivation_X, Derivation.add_apply, Pi.add_apply]
    ring
  map_smul' a v := by
    apply MvPolynomial.derivation_ext
    intro j
    simp only [mkDerivation_X, Derivation.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem chartEulerDerivation_X (i : Fin 5) (v : Fin 5 → ChartPolynomial i)
    (j : {j : Fin 5 // j ≠ i}) : chartEulerDerivation i v (X j) = v j - X j * v i :=
  mkDerivation_X _ _ _

theorem chartEulerDerivation_coordinates (i : Fin 5) (v : Fin 5 → ChartPolynomial i) (j : Fin 5) :
    chartEulerDerivation i v (normalizedCoordinate i j) = v j - normalizedCoordinate i j * v i := by
  by_cases h : j = i
  · subst j
    simp
  · simpa only [normalizedCoordinate, dite_eq_right h] using chartEulerDerivation_X i v ⟨j, h⟩

theorem chartEulerDerivation_ker (i : Fin 5) :
    (chartEulerDerivation i).ker = Submodule.span (ChartPolynomial i) {normalizedCoordinate i} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v i, ?_⟩
    funext j
    have h := congrArg (fun D : Derivation ℂ (ChartPolynomial i) (ChartPolynomial i) => D (normalizedCoordinate i j)) hv
    rw [chartEulerDerivation_coordinates, Derivation.zero_apply, sub_eq_zero] at h
    exact (mul_comm _ _).trans h.symm
  · rintro ⟨a, rfl⟩
    apply MvPolynomial.derivation_ext
    intro j
    simp [normalizedCoordinate, j.property, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem chartEulerDerivation_surjective (i : Fin 5) : Function.Surjective (chartEulerDerivation i) := by
  intro D
  classical
  let v (j : Fin 5) : ChartPolynomial i := if h : j = i then 0 else D (X ⟨j, h⟩)
  refine ⟨v, ?_⟩
  apply MvPolynomial.derivation_ext
  intro j
  simp [v, j.property]

/-- On each standard affine chart the coordinate cokernel is the module of
algebraic derivations of that chart. -/
def chartEulerCokernelEquivDerivations (i : Fin 5) :
    ((Fin 5 → ChartPolynomial i) ⧸ Submodule.span (ChartPolynomial i) {normalizedCoordinate i}) ≃ₗ[ChartPolynomial i]
      Derivation ℂ (ChartPolynomial i) (ChartPolynomial i) :=
  (Submodule.quotEquivOfEq _ _ (chartEulerDerivation_ker i).symm).trans
    ((chartEulerDerivation i).quotKerEquivOfSurjective (chartEulerDerivation_surjective i))

/-- Reframing by an invertible coordinate ratio gives the derivation of the
new affine coordinate. The identity applies in the actual overlap ring. -/
theorem derivation_coordinate_transition {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (x v : Fin 5 → A) (i j k : Fin 5) (u : Aˣ) (hu : (u : A) = x j)
    (hD : ∀ l : Fin 5, D (x l) = v l - x l * v i) :
    D ((↑u⁻¹ : A) * x k) = (↑u⁻¹ : A) * v k - ((↑u⁻¹ : A) * x k) * ((↑u⁻¹ : A) * v j) := by
  have hi : (↑u⁻¹ : A) * (u : A) = 1 := Units.inv_mul u
  have hinv := D.leibniz_of_mul_eq_one hi
  rw [hu] at hinv hi
  rw [D.leibniz, hinv, hD j, hD k]
  simp only [smul_eq_mul]
  linear_combination ((↑u⁻¹ : A) * x k * v i) * hi

private theorem chartIndex_card (i : Fin 5) : Fintype.card (ChartIndex i) = 4 := by
  fin_cases i <;> decide

def omitCoordinate (i : Fin 5) (j : ChartIndex i) : Set.powersetCard (ChartIndex i) 3 :=
  ⟨Finset.univ.erase j, by
    change (Finset.univ.erase j).card = 3
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, chartIndex_card]⟩

def coordinateOmission (i : Fin 5) : ChartIndex i ≃ Set.powersetCard (ChartIndex i) 3 :=
  Equiv.ofBijective (omitCoordinate i) ⟨by
    intro j k h
    by_contra hn
    have he : j ∈ (omitCoordinate i k).val := Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
    rw [← h] at he
    exact Finset.notMem_erase j _ he, by
    intro s
    have hcard : s.valᶜ.card = 1 := by rw [Finset.card_compl, chartIndex_card, s.property]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, Subtype.ext ?_⟩
    ext k
    have hk : k ∉ s.val ↔ k = j := by
      rw [← Finset.mem_compl, hj, Finset.mem_singleton]
    change k ∈ Finset.univ.erase j ↔ k ∈ s.val
    have hh := not_congr hk
    simpa using hh.symm⟩

def contractionParity (i : Fin 5) (j : ChartIndex i) : ℕ :=
  i.val + if j.val < i then j.val.val else j.val.val - 1

def alternatingSign (i : Fin 5) (j : ChartIndex i) : ChartPolynomial i :=
  (-1 : ChartPolynomial i) ^ contractionParity i j

private theorem alternatingSign_mul_self (i : Fin 5) (j : ChartIndex i) :
    alternatingSign i j * alternatingSign i j = 1 := by
  unfold alternatingSign
  rw [← mul_pow]
  simp

private def signedContractionCoordinates (i : Fin 5) :
    (ChartIndex i → ChartPolynomial i) ≃ₗ[ChartPolynomial i]
      (Set.powersetCard (ChartIndex i) 3 → ChartPolynomial i) where
  toFun a s := let j := (coordinateOmission i).symm s; alternatingSign i j * a j
  invFun b j := alternatingSign i j * b (coordinateOmission i j)
  left_inv a := by
    funext j
    simp [← mul_assoc, alternatingSign_mul_self]
  right_inv a := by
    funext j
    simp [← mul_assoc, alternatingSign_mul_self]
  map_add' a b := by funext s; simp [Pi.add_apply, mul_add]
  map_smul' z a := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def derivationCoordinates (i : Fin 5) :
    Derivation ℂ (ChartPolynomial i) (ChartPolynomial i) ≃ₗ[ChartPolynomial i]
      (ChartIndex i → ChartPolynomial i) where
  toFun D j := D (X j)
  invFun a := mkDerivation ℂ a
  left_inv D := by apply MvPolynomial.derivation_ext; simp
  right_inv a := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev chartThreeFormBasis (i : Fin 5) :=
  (KaehlerDifferential.mvPolynomialBasis ℂ (ChartIndex i)).exteriorPower 3

/-- Contracting the normalized rank-four coordinate volume identifies the
local Euler cokernel with the third exterior power of native Kähler
differentials. The signs use the ambient order of the five coordinates. -/
def chartEulerCokernelEquivThreeForms (i : Fin 5) :
    ((Fin 5 → ChartPolynomial i) ⧸ Submodule.span (ChartPolynomial i) {normalizedCoordinate i}) ≃ₗ[ChartPolynomial i]
      ⋀[ChartPolynomial i]^3 Ω[ChartPolynomial i⁄ℂ] :=
  (chartEulerCokernelEquivDerivations i).trans
    ((derivationCoordinates i).trans
      ((signedContractionCoordinates i).trans (chartThreeFormBasis i).equivFun.symm))

theorem chartEulerCokernelEquivThreeForms_coeff
    (i : Fin 5) (v : Fin 5 → ChartPolynomial i) (j : ChartIndex i) :
    (chartThreeFormBasis i).equivFun (chartEulerCokernelEquivThreeForms i (Submodule.Quotient.mk v))
      (omitCoordinate i j) = alternatingSign i j * (v j - X j * v i) := by
  rw [chartEulerCokernelEquivThreeForms]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change alternatingSign i ((coordinateOmission i).symm (coordinateOmission i j)) *
    (chartEulerCokernelEquivDerivations i (Submodule.Quotient.mk v))
      (X ((coordinateOmission i).symm (coordinateOmission i j))) = _
  rw [Equiv.symm_apply_apply]
  change alternatingSign i j * ((chartEulerDerivation i).quotKerEquivOfSurjective
    (chartEulerDerivation_surjective i) ((Submodule.quotEquivOfEq _ _ (chartEulerDerivation_ker i).symm)
      (Submodule.Quotient.mk v))) (X j) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, chartEulerDerivation_X]

#print axioms chartPolynomialEquiv_equation
#print axioms chartEulerCokernelEquivDerivations
#print axioms derivation_coordinate_transition
#print axioms chartEulerCokernelEquivThreeForms_coeff

end

end MumfordUpstream.CubicProjectiveEulerCharts

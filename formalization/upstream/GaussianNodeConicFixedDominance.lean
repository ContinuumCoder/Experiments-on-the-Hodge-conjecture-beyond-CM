import Mumford.SpecializationLift
import MumfordUpstream.GaussianNodeConicDominance
import MumfordUpstream.GaussianFixedNormalizedIntegral

/-! Dominance of the marked conic on every nonzero Gaussian parameter
fibre. The affine fibre ring is formed by the original parameter. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.QuadraticCover Mumford.PolynomialParameter
open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private abbrev A := MvPolynomial (Option (Fin 4)) ℂ
private abbrev B := MvPolynomial (Fin 4) ℂ

abbrev GaussianNodeConicFibreRing (p : IncidenceIndex → ℂ) (c : ℂ) :=
  FibreRing (gaussianNodeConicParameter p) c

abbrev gaussianNodeConicFibreSpecialization (p : IncidenceIndex → ℂ) (c : ℂ) :
    GaussianNodeConicRing p →ₐ[ℂ] GaussianNodeConicFibreRing p c :=
  specialization (gaussianNodeConicParameter p) c

/-- The affine conic chart map commutes with the actual fibre quotients. -/
def gaussianNodeConicFibreChartMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) :
    GaussianFixedWeierstrassRing p c →ₐ[ℂ] GaussianNodeConicFibreRing p c :=
  specializationLift (weierstrassParameterUnit p : WeierstrassOpenRing p) c
    ((gaussianNodeConicFibreSpecialization p c).comp (gaussianNodeConicChartMap p hp))
    (by rw [AlgHom.comp_apply,gaussianNodeConicChartMap_parameter,specialization_parameter])

theorem gaussianNodeConicFibreChartMap_apply (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c : ℂ) (a : WeierstrassOpenRing p) :
    gaussianNodeConicFibreChartMap p hp c (gaussianFixedWeierstrassSpecialization p c a) =
      gaussianNodeConicFibreSpecialization p c (gaussianNodeConicChartMap p hp a) := rfl

def gaussianNodeConicFibreNormalizedMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) :
    GaussianFixedNormalizedRing p c →ₐ[ℂ] GaussianNodeConicFibreRing p c :=
  (gaussianNodeConicFibreChartMap p hp c).comp (gaussianFixedNormalizedToWeierstrass p c)

private theorem gaussianNodeConicFibre_base_injective (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) :
    Function.Injective ((gaussianNodeConicFibreNormalizedMap p hp c).toRingHom.comp
      (algebraMap B (GaussianFixedNormalizedRing p c))) := by
  let ρ : B →+* GaussianNodeConicFibreRing p c :=
    (gaussianNodeConicFibreNormalizedMap p hp c).toRingHom.comp (algebraMap B (GaussianFixedNormalizedRing p c))
  change Function.Injective ρ
  apply ringHom_injective_of_map_eq_zero ρ
  intro q hq
  apply MvPolynomial.rename_injective (Fin.castSucc : Fin 4 → Fin 5) (Fin.castSucc_injective 4)
  rw [map_zero]
  apply weierstrassPolynomial_eq_zero_of_cofinite_nodeSlopeValues p hp _
  intro c' s hc' hs hs₁
  obtain ⟨badT,hT,hT'⟩ := gaussianNodeConicCofinite_scalarBoundary p hp hc hs hs₁
  refine ⟨badT,hT,fun t ht => ?_⟩
  obtain ⟨y,hY,hD,badU,hU,hU'⟩ := hT' t ht
  refine ⟨y,badU,hU,fun u hu => ?_⟩
  obtain ⟨badX,hX,hX'⟩ := hU' u hu
  refine ⟨badX,hX,fun x hx => ?_⟩
  let v : Fin 4 → ℂ := ![c,s,y,u]
  obtain ⟨χ,hχ⟩ := exists_gaussianNodeConic_character p v x (hX' x hx)
  have hv (i : Fin 4) : χ (algebraMap A (GaussianNodeConicRing p) (MvPolynomial.X (some i))) = v i := by
    rw [hχ]
    simp [gaussianNodeConicScalarEval]
  have hx' : χ (algebraMap A (GaussianNodeConicRing p) (MvPolynomial.X none)) = x := by
    rw [hχ]
    simp [gaussianNodeConicScalarEval]
  have hcp : χ (gaussianNodeConicParameter p) = algebraMap ℂ ℂ c := hv 0
  let χ' := specializationLift (gaussianNodeConicParameter p) c χ hcp
  have hD' : MvPolynomial.eval v (gaussianNodeDenominator p) ≠ 0 := by
    rw [gaussianNodeDenominator_eval]
    exact hD
  have hParam : MvPolynomial.eval v (gaussianNodeNumerator p) =
      t * MvPolynomial.eval v (gaussianNodeDenominator p) := by
    rw [gaussianNodeNumerator_eval,gaussianNodeDenominator_eval]
    exact (div_eq_iff hD).mp hY
  have H : χ' (ρ q) = 0 := by rw [hq,map_zero]
  change χ' (gaussianNodeConicFibreChartMap p hp c
    (gaussianFixedNormalizedToWeierstrass p c (algebraMap B (GaussianFixedNormalizedRing p c) q))) = 0 at H
  rw [gaussianFixedNormalizedToWeierstrass_base,gaussianNodeConicFibreChartMap_apply,
    specializationLift_apply] at H
  rw [gaussianNodeConicChartMap_base_readout p hp χ v x t hv hx' hD' hParam,
    weierstrassBaseFromNormalizedCoordinates_rename] at H
  change weierstrassBaseFromNormalizedCoordinates p c' (gaussianNodeSlopeCoordinates p s t y u x)
    (MvPolynomial.rename Fin.castSucc q) = 0
  rw [weierstrassBaseFromNormalizedCoordinates_rename]
  exact H

theorem gaussianNodeConicFibreNormalizedMap_injective (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) :
    Function.Injective (gaussianNodeConicFibreNormalizedMap p hp c) := by
  let D := GaussianFixedQuadraticAlgebra p c
  let N := GaussianFixedNormalizedRing p c
  let R := GaussianNodeConicFibreRing p c
  let d := localizedDenominator (gaussianFixedNormalizedRadicand p c) (gaussianFixedNormalizedDenominator p)
  let F : N →+* R := (gaussianNodeConicFibreNormalizedMap p hp c).toRingHom
  change Function.Injective F
  apply injective_of_away_algebraMap_comp d F
  let : IsDomain D := gaussianFixedQuadraticAlgebra_isDomain p c hc
  let H : D →+* R := F.comp (algebraMap D N)
  change Function.Injective H
  have hMonic : (rootEquation (gaussianFixedNormalizedRadicand p c)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by decide)
  have hI : Algebra.IsIntegral B D := AdjoinRoot.isIntegral_of_monic hMonic
  refine injective_of_integral_algebraMap_comp (R := B) H hI.isIntegral ?_
  have hComp : H.comp (algebraMap B D) = F.comp (algebraMap B N) := by
    apply RingHom.ext
    intro q
    exact congrArg F (IsScalarTower.algebraMap_apply B D N q).symm
  rw [hComp]
  exact gaussianNodeConicFibre_base_injective p hp c hc

def gaussianNodeConicFibreMorphism (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) :
    affineSchemeOver ℂ (GaussianNodeConicFibreRing p c) ⟶ affineSchemeOver ℂ (GaussianFixedNormalizedRing p c) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (gaussianNodeConicFibreNormalizedMap p hp c)

theorem gaussianNodeConicFibreMorphism_isDominant (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) : IsDominant (gaussianNodeConicFibreMorphism p hp c).left := by
  let F := (gaussianNodeConicFibreNormalizedMap p hp c).toRingHom
  constructor
  change DenseRange (PrimeSpectrum.comap F)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro q hq
  have he : F q = 0 := hq
  have hz : q = 0 := gaussianNodeConicFibreNormalizedMap_injective p hp c hc (he.trans (map_zero F).symm)
  simpa only [hz] using (nilradical (GaussianFixedNormalizedRing p c)).zero_mem

#print axioms gaussianNodeConicFibreMorphism_isDominant

end
end MumfordUpstream.GaussianWeierstrassScheme

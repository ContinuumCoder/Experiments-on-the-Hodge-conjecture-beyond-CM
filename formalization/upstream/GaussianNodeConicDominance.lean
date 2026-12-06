import Mumford.IntegralRingHomInjection
import MumfordUpstream.GaussianNodeBaseVanishing
import MumfordUpstream.GaussianNodeConicScalarBoundary
import MumfordUpstream.GaussianWeierstrassIntegralTarget
import MumfordUpstream.ComplexPointDominantOpen

/-! The affine conic dominates the actual marked Weierstrass quotient. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.QuadraticCover AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private abbrev A := MvPolynomial (Option (Fin 4)) ℂ

private theorem gaussianNodeConicChartMap_base_injective
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Function.Injective ((gaussianNodeConicChartMap p hp).toRingHom.comp (openBase p)) := by
  let F : WeierstrassBase →+* GaussianNodeConicRing p :=
    (gaussianNodeConicChartMap p hp).toRingHom.comp (openBase p)
  change Function.Injective F
  apply ringHom_injective_of_map_eq_zero F
  intro q hq
  apply weierstrassPolynomial_eq_zero_of_cofinite_nodeSlopeValues p hp q
  intro c s hc hs hs₁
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
  have hD' : MvPolynomial.eval v (gaussianNodeDenominator p) ≠ 0 := by
    rw [gaussianNodeDenominator_eval]
    exact hD
  have hParam : MvPolynomial.eval v (gaussianNodeNumerator p) =
      t * MvPolynomial.eval v (gaussianNodeDenominator p) := by
    rw [gaussianNodeNumerator_eval,gaussianNodeDenominator_eval]
    exact (div_eq_iff hD).mp hY
  have hRead := gaussianNodeConicChartMap_base_readout p hp χ v x t hv hx' hD' hParam q
  change gaussianNodeConicChartMap p hp (openBase p q) = 0 at hq
  rw [hq,map_zero] at hRead
  exact hRead.symm

theorem gaussianNodeConicChartMap_injective (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Function.Injective (gaussianNodeConicChartMap p hp) := by
  let F := (gaussianNodeConicChartMap p hp).toRingHom
  change Function.Injective F
  apply injective_of_away_algebraMap_comp (weierstrassDenominator p) F
  let : IsDomain (WeierstrassRing p) := rawWeierstrass_isDomain p
  let H := F.comp (algebraMap (WeierstrassRing p) (WeierstrassOpenRing p))
  change Function.Injective H
  have hMonic : (weierstrassEquation p).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hI : Algebra.IsIntegral WeierstrassBase (WeierstrassRing p) := AdjoinRoot.isIntegral_of_monic hMonic
  exact injective_of_integral_algebraMap_comp (R := WeierstrassBase) H hI.isIntegral
    (gaussianNodeConicChartMap_base_injective p hp)

def gaussianNodeConicMorphism (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    affineSchemeOver ℂ (GaussianNodeConicRing p) ⟶ affineSchemeOver ℂ (WeierstrassOpenRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (gaussianNodeConicChartMap p hp)

instance (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    IsDominant (gaussianNodeConicMorphism p hp).left := by
  let F := (gaussianNodeConicChartMap p hp).toRingHom
  constructor
  change DenseRange (PrimeSpectrum.comap F)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro q hq
  have he : F q = 0 := hq
  have hz : q = 0 := gaussianNodeConicChartMap_injective p hp (he.trans (map_zero F).symm)
  simpa only [hz] using (nilradical (WeierstrassOpenRing p)).zero_mem

#print axioms gaussianNodeConicChartMap_injective

end
end MumfordUpstream.GaussianWeierstrassScheme

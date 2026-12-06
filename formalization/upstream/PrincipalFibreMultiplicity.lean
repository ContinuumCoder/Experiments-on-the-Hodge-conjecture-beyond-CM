import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Parameter.WeightedEuler
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Tor.EulerTransport

/-! The local length of a flat fibre as a sum of the weighted orders on
its horizontal components. -/

namespace MumfordUpstream.PrincipalFibreMultiplicity

open CategoryTheory IsLocalRing
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Pointwise TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]

/-- For a regular parameter and a finite module whose fibre is isolated,
the quotient length is the sum of orders weighted by the actual lengths
at every nonclosed support prime. -/
theorem exists_weightedOrderSum_of_isolated_fibre (r : R) (hr : r ≠ 0) (hrm : r ∈ maximalIdeal R)
    (M : ModuleCat.{u} R) [Module.Finite R M] (hreg : IsSMulRegular M r)
    (hisolated : Module.support R M ∩ Module.support R (R ⧸ Ideal.span (Set.singleton r)) ⊆
      {closedPoint R}) :
    ∃ S : Finset (PrimeSpectrum R),
      (∀ p, p ∈ S ↔ p ∈ Module.support R M ∧ p ≠ closedPoint R) ∧
      ((Module.length R (QuotSMulTop r M)).toNat : ℚ) =
        ∑ p ∈ S, ((FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal) M).toNat : ℚ) *
          ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal r)).toNat : ℚ) := by
  let N := ModuleCat.of R (R ⧸ Ideal.span (Set.singleton r))
  obtain ⟨S, hS, hZero, hEuler⟩ := Parameter.WeightedEuler.exists_sum R M r hisolated hr hrm
  have hLength : Tor.Euler.euler R M N 1 = ((Module.length R (QuotSMulTop r M)).toNat : ℚ) :=
    (Tor.EulerTransport.iso_right R M (Parameter.PrimeEuler.quotientEquiv R r).toModuleIso 1).trans
      (Principal.Tor.euler_length R r (IsSMulRegular.of_ne_zero hr) M hreg 1)
  refine ⟨S, fun p => ⟨fun hp => ⟨(hS p hp).1, (hS p hp).2.1⟩, ?_⟩, hLength.symm.trans hEuler⟩
  intro ⟨hp, hpne⟩
  by_contra hn
  let : Subsingleton (Localization.AtPrime p.asIdeal ⊗[R] M) :=
    Module.length_eq_zero_iff.mp (hZero p hp hpne hn)
  have hSub : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) :=
    (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).injective.subsingleton
  exact (Module.notMem_support_iff.mpr hSub) hp

#print axioms exists_weightedOrderSum_of_isolated_fibre

end

end MumfordUpstream.PrincipalFibreMultiplicity


import MumfordUpstream.PolarizedImage
import MumfordUpstream.WeightOnePolarizationPullback

/-! # Extending the normalized comparison across its supported image -/

namespace Mumford

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.Betti (weightOnePolarizationPullback)

noncomputable section

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]

/-- A prescribed Hodge map on a substructure extends across an injective
Hodge map into a polarized weight-one structure. The adjoint is formed
using the pulled-back polarization, so its restriction is the identity. -/
theorem exists_hodgeMap_extension_of_injective
    (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V) (L : WeightOneHodgeStructure W)
    (P : CM.Polarization.WeightOnePolarization J) (i : U →ₗ[ℚ] V)
    (hi : Function.Injective i) (hI : IsHodgeMap H J i)
    (f : U →ₗ[ℚ] W) (hF : IsHodgeMap H L f) :
    ∃ u : V →ₗ[ℚ] W, IsHodgeMap J L u ∧ u.comp i = f := by
  let : FiniteDimensional ℚ U := H.finiteDimensional
  let : FiniteDimensional ℚ V := J.finiteDimensional
  let P₀ := weightOnePolarizationPullback H J P i hi hI
  let e₀ := P₀.form.flip.toDual P₀.nondegenerate.flip
  let e := P.form.flip.toDual P.nondegenerate.flip
  let r : V →ₗ[ℚ] U := e₀.symm.toLinearMap.comp ((Module.Dual.transpose i).comp e.toLinearMap)
  have hr (x : U) (y : V) : P.form (i x) y = P₀.form x (r y) := by
    have h := congrArg (fun g : Module.Dual ℚ U => g x)
      (e₀.apply_symm_apply ((Module.Dual.transpose i) (e y)))
    exact h.symm
  have hR := isHodgeMap_of_polarization_adjoint H J P₀ P i r hI hr
  have hri : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change r (i x) = x
    apply e₀.injective
    ext y
    have h := (hr y (i x)).symm
    change P₀.form y (r (i x)) = P.form (i y) (i x) at h
    exact h
  refine ⟨f.comp r, hF.comp hR, ?_⟩
  rw [LinearMap.comp_assoc, hri, LinearMap.comp_id]

#print axioms exists_hodgeMap_extension_of_injective

end

end Mumford

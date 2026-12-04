import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.RiemannRealization
import OAI.Geometry.ComplexTorus.RiemannProjectivity.ProjectivityCriterion

/-! # The weight-one realization in Mumford §3

This file is checked separately against the OpenAI `math/lean` sources.
The manuscript applies Riemann realization after constructing a polarized
rational Hodge structure on the quaternion module.
-/

namespace Mumford

open OAI.AlgebraicGeometry

/-- A polarized rational Hodge structure of weight one has a realization in the
actual rational first cohomology of an abelian variety, with comparison on
both Hodge summands. -/
theorem polarizedWeightOneH1Realized
    {U : Type} [AddCommGroup U] [Module ℚ U]
    (H : ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure U)
    (P : ComplexMultiplication.CM.Polarization.WeightOnePolarization H) :
    Nonempty (ComplexMultiplication.CMKnownResults.CM.HodgeRealization H) :=
  HodgeConjecture.CMVariety.RiemannRealization.CM.Abelian.riemannH1Realization_of_RiemannProjectivity
    OAI.Geometry.ComplexTorus.RiemannProjectivity.ProjectivityCriterion.riemann_projectivity_criterion
    U H ⟨P⟩

#print axioms polarizedWeightOneH1Realized

end Mumford

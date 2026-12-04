import MumfordUpstream.AnalyticPointJetAction
import MumfordUpstream.CubicPointResidueModule

/-! The first filtered term in the paper's point-direct-image calculation is
realized in the dual of the analytic first-jet algebra. -/

namespace MumfordUpstream.CubicAnalyticJets

open Mumford.PointDirectImage
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- When `F^5` is zero the first filtered term consists of constant
distributions with coefficients in `F^4`. -/
def levelOneDistribution (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h5 : F 5 = ⊥) :
    level F 1 →ₗ[ℂ] (AnalyticFirstJets 5 →ₗ[ℂ] H) :=
  (valueJetEmbedding 5).comp ((F 4).subtype.comp (levelOneEquiv F hF h5).toLinearMap)

theorem levelOneDistribution_injective
    (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h5 : F 5 = ⊥) :
    Function.Injective (levelOneDistribution F hF h5) :=
  (valueJetEmbedding_injective 5).comp (Subtype.val_injective.comp (levelOneEquiv F hF h5).injective)

theorem pointJetAction_levelOneDistribution
    (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h5 : F 5 = ⊥)
    (r : OriginGerm 5) (x : level F 1) :
    pointJetAction 5 r (levelOneDistribution F hF h5 x) = valueHom 0 r • levelOneDistribution F hF h5 x :=
  pointJetAction_value r ((levelOneEquiv F hF h5 x).val)

/-- The equivariance of the actual analytic point map suffices for the
maximal-ideal square to vanish. Its action need not be imposed separately. -/
theorem analyticDoublePoleQuotient_of_equivariantPointMap
    {f : OriginGerm 5} (hf : f ≠ 0)
    (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h5 : F 5 = ⊥)
    [FiniteDimensional ℂ (F 4)] (h4 : Module.finrank ℂ (F 4) = 4)
    (q : doublePoleSpace f →ₗ[ℂ] level F 1) (hq : Function.Surjective q)
    (hlinear : ∀ (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution F hF h5 (q (numeratorToDoublePole hf (r • a))) =
        pointJetAction 5 r (levelOneDistribution F hF h5 (q (numeratorToDoublePole hf a))))
    (hdf : derivativeGerm (Fin.last 4) f = 2 * coordinate 5 (Fin.last 4))
    (hder : ∀ a : doublePoleSpace f,
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic f)⁻¹ → q a = 0)
    (p : doublePoleSpace f) : q p = 0 ↔ doublePoleJet hf p = 0 := by
  let e := levelOneEquiv F hF h5
  let : FiniteDimensional ℂ (level F 1) := FiniteDimensional.of_injective e.toLinearMap e.injective
  refine analyticDoublePoleResidueQuotient_zero_iff hf q hq (e.finrank_eq.trans h4) (fun r a => ?_)
    (pointQuotient_covering_zero_of_reciprocal_derivative hf hdf q hder) p
  apply levelOneDistribution_injective F hF h5
  rw [hlinear, pointJetAction_levelOneDistribution, map_smul]

#print axioms levelOneDistribution_injective
#print axioms analyticDoublePoleQuotient_of_equivariantPointMap

end

end MumfordUpstream.CubicAnalyticJets

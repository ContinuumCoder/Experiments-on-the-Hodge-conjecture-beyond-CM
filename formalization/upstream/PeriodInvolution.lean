import MumfordUpstream.PeriodIntervalChainNaturality
import MumfordUpstream.CyclicPeriodRationalPrimitiveProjector

/-! Half-turn differences lie in the anti-invariant summand.
For the Gaussian cover this is the rational primitive summand. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A difference against an actual involution is anti-invariant in
native rational homology. -/
theorem periodEdgeDifference_involution_antiInvariant
    {X : TopCat.{0}} (a : TopCat.I ⟶ X) (d : X ⟶ X) (hd : d ≫ d = 𝟙 X)
    (h₀ : d (a 0) = a 0) (h₁ : d (a 1) = a 1) :
    let z := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a d h₀ h₁)
    singularHomologyPushforward (R := ℚ) d 1 z = -z := by
  dsimp only
  rw [singularHomologyPushforward_class,← map_neg]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  change (singularScalarChainMap (R := ℚ) d).f 1
      (periodEdge (R := ℚ) (a ≫ d)-periodEdge (R := ℚ) a) =
    -(periodEdge (R := ℚ) (a ≫ d)-periodEdge (R := ℚ) a)
  rw [map_sub,periodEdge_pushforward,periodEdge_pushforward,Category.assoc,hd,Category.comp_id]
  abel

#print axioms periodEdgeDifference_involution_antiInvariant

end

end MumfordUpstream

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Polynomial Mumford.CyclicPeriodField

noncomputable section

/-- The involution cut singles out the two primitive fourth-root
characters over the rationals. -/
theorem gaussian_primitiveProjector_fixes_neg_deckSquare
    {V : Type} [AddCommGroup V] [Module ℚ V] (T : End ℚ V) (x : V)
    (hx : (T^2) x = -x) :
    (aeval T (primitiveDeckProjectorPolynomial .gaussian)) x = x := by
  apply primitiveDeckProjector_fixes_ker
  change (aeval T (X^2+1 : ℚ[X])) x = 0
  rw [map_add,map_pow,aeval_X,map_one,LinearMap.add_apply,End.one_apply,hx,neg_add_cancel]

#print axioms gaussian_primitiveProjector_fixes_neg_deckSquare

end

end MumfordUpstream.CyclicPeriodCompactCurve

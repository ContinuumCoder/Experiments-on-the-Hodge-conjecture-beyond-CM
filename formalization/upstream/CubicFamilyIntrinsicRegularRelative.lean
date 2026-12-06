import MumfordUpstream.CubicFamilyRegularRelativeBetti
import MumfordUpstream.CubicFamilyIntrinsicOrdinaryDeck

/-! The compact Deligne intersection group maps injectively into the
actual regular ambient pair, with its literal involution. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set
open Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
  range (movingSectionAmbientPoint q.rows q.2))

def cubicFamilyIH4ToRegularRelativeBetti :=
  (cubicFamilyRelativeBettiRestrict q 6).hom.comp <|
    (cubicFamilyOrdinaryPointKernel q).subtype.comp (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ).toLinearMap

theorem cubicFamilyIH4ToRegularRelativeBetti_injective :
    Function.Injective (cubicFamilyIH4ToRegularRelativeBetti q hJ) := by
  let : IsIso (cubicFamilyRelativeBettiRestrict q 6) := cubicFamilyRelativeBettiRestrict_isIso q hJ 6 (by decide)
  exact (ConcreteCategory.bijective_of_isIso (cubicFamilyRelativeBettiRestrict q 6)).1.comp
    (Subtype.val_injective.comp (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ).injective)

theorem cubicFamilyIH4ToRegularRelativeBetti_deck (x : cubicFamilyIntersectionCohomology q 4) :
    cubicFamilyIH4ToRegularRelativeBetti q hJ (cubicFamilyIH4Sign q x) =
      cubicFamilyRegularRelativeDeck q 6 (cubicFamilyIH4ToRegularRelativeBetti q hJ x) := by
  let a := cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ
  let b := cubicFamilyRelativeBettiRestrict q 6
  change b (a (cubicFamilyIH4Sign q x)).val = cubicFamilyRegularRelativeDeck q 6 (b (a x).val)
  rw [cubicFamilyIH4OrdinaryPointKernelDeckEquiv_deck]
  exact ConcreteCategory.congr_hom (cubicFamilyRelativeBettiRestrict_deck q 6) (a x).val

#print axioms cubicFamilyIH4ToRegularRelativeBetti_injective
#print axioms cubicFamilyIH4ToRegularRelativeBetti_deck

end
end MumfordUpstream.CubicAmbientTopology

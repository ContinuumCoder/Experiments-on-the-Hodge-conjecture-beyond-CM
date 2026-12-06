import MumfordUpstream.PuncturedPlaneLocalSystem
import Mumford.RationalLerayEdgeNaturality

/-! # The actual affine first Leray comparison in all required degrees -/

namespace MumfordUpstream.CurveAffineFirstStep

open CategoryTheory Limits TopologicalSpace
open Mumford.AffinePunctureCover Mumford.PuncturedPlaneLocalSystem
open Mumford.FiberBettiStalk Mumford.FiberLocalSystem
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveAffineVanishing
open Mumford.RationalLerayEdgeNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.{0} ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

variable {ι : Type} [Finite ι] (P : Punctures ι)

private abbrev S := TopCat.of (puncturedPlane P)

/-- On the punctured affine base, actual product charts give the first
Leray isomorphism in every degree at least two. This includes the
divisor degree three and the ambient degree five. -/
theorem affineFirstStep_isIso {X : TopCat.{0}} (f : X ⟶ S P)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (q : ℕ) (hq : 1 ≤ q)
    (hChart : ∀ (t : S P) (V : Opens (S P)), t ∈ V → ∃ (U : Opens (S P)), t ∈ U ∧ U ≤ V ∧
      _root_.IsPreconnected (U : Set (S P)) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    IsIso ((firstStepToDegreeOne (S P) (q : ℤ)).app (directImageConstant f)) := by
  have h := lowerTailAt_isZero_of_dimensionOne f (q + 1) (by omega) (fun m _ p hp =>
    sheafCohomology_isZero_of_ge_two P _ (directImage_hasLocalGermBasis f I m hChart) p hp)
  have hq' : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
  unfold lowerDirectImageTailAt at h
  rw [hq'] at h
  push_cast at h
  exact firstStepToDegreeOne_isIso (S P) (q : ℤ) (directImageConstant f) h.1 h.2

#print axioms affineFirstStep_isIso

end

end MumfordUpstream.CurveAffineFirstStep

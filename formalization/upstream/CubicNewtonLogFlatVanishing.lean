import MumfordUpstream.CubicNewtonCartierFourModule
import MumfordUpstream.CubicNewtonCartierTopVanishing
import Mumford.CubicToricBlowupProper
import MumfordUpstream.AffineFlatModuleCohomology
import MumfordUpstream.HigherDirectImageFaithfullyFlatLocal
import Mumford.CubicToricZeroPoleH1

/-! The cohomology vanishing for the actual logarithmic terms persists
after flat affine base change. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.AffineFlatModuleCohomology MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem nativeFour_H1_zero : schemeHZero (newtonExceptionalLogForms 4) 1 := by
  let X := witnessNewtonScheme
  let F := SheafOfModules.toSheaf X.ringCatSheaf ⋙ Sheaf.functorH (Opens.grothendieckTopology X) 1
  let f := fun i => F.obj (newtonFourCoefficientModule i)
  have z : IsZero (∏ᶜ f) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Pi.hom_ext
    intro i
    exact (witnessToricZeroPoleCoefficient_H1_zero (fourHeightIndex i)).eq_of_tgt _ _
  exact z.of_iso ((F.mapIso newtonExceptionalFourModuleIso).symm ≪≫
    PreservesProduct.iso F newtonFourCoefficientModule)

private theorem newtonCompact : CompactSpace witnessNewtonScheme := by
  let : QuasiCompact witnessNewtonToAmbient := inferInstance
  let : IsAffine ambientNewtonSpace := by unfold ambientNewtonSpace; infer_instance
  have h : IsCompact (Set.univ : Set witnessNewtonScheme) := by
    simpa using QuasiCompact.isCompact_preimage (f := witnessNewtonToAmbient)
      (Set.univ : Set ambientNewtonSpace) isOpen_univ isCompact_univ
  exact ⟨h⟩

variable {T Y : Scheme.{0}} [IsAffine T] {a : Y ⟶ witnessNewtonScheme} {b : Y ⟶ T}
  {g : T ⟶ ambientNewtonSpace} [Flat g]

theorem newtonExceptionalFour_flatCohomology_zero (H : IsPullback a b witnessNewtonToAmbient g) :
    schemeHZero ((Scheme.Modules.pullback a).obj (newtonExceptionalLogForms 4)) 1 ∧
    schemeHZero ((Scheme.Modules.pullback a).obj (newtonExceptionalLogForms 4)) 2 := by
  let : CompactSpace witnessNewtonScheme := newtonCompact
  let : IsAffine ambientNewtonSpace := by unfold ambientNewtonSpace; infer_instance
  let : (newtonExceptionalLogForms 4).IsQuasicoherent := newtonExceptionalLogForms_isQuasicoherent 4
  exact ⟨affineSchemeCohomology_isZero_after_flat H _ 1 nativeFour_H1_zero,
    affineSchemeCohomology_isZero_after_flat H _ 2 newtonCartierFour_H2_zero⟩

theorem newtonExceptionalTop_flatCohomology_one_zero (H : IsPullback a b witnessNewtonToAmbient g) :
    schemeHZero ((Scheme.Modules.pullback a).obj (newtonExceptionalLogForms 5)) 1 := by
  let : CompactSpace witnessNewtonScheme := newtonCompact
  let : IsAffine ambientNewtonSpace := by unfold ambientNewtonSpace; infer_instance
  let : (newtonExceptionalLogForms 5).IsQuasicoherent := newtonExceptionalLogForms_isQuasicoherent 5
  exact affineSchemeCohomology_isZero_after_flat H _ 1 newtonCartierTop_H1_zero

#print axioms newtonExceptionalFour_flatCohomology_zero
#print axioms newtonExceptionalTop_flatCohomology_one_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

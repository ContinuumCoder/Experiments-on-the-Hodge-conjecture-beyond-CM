import MumfordUpstream.IntegralModuleDenseRestriction
import MumfordUpstream.AlgebraicCartierLogKernel
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal

/-! Logarithmic sections on a smooth scheme are determined on a dense open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open IntegralModuleDenseRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance denseCartierTensor (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private def restrictTensor {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M N : X.Modules) : (M ⊗ N).restrict f ≅ M.restrict f ⊗ N.restrict f :=
  let R := Scheme.Modules.restrictFunctor f
  let e := Scheme.Modules.restrictFunctorIsoPullback f
  R.mapIso (TensorSections.monoidalTensorObjIso M N) ≪≫
    e.app _ ≪≫
    PullbackTensorMonoidal.Scheme.Modules.pullbackTensorObjIsoOfIsOpenImmersion f M N ≪≫
    Invertible.Scheme.Modules.tensorObjCongr (e.symm.app M) (e.symm.app N) ≪≫
    (TensorSections.monoidalTensorObjIso (M.restrict f) (N.restrict f)).symm

private abbrev idealModule {X E : Scheme.{0}} (c : E ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule c

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) (q : ℕ)
  (hI : Invertible.Scheme.Modules.IsInvertible (idealModule c))

include hI in
private theorem simplePole_localFrames [Smooth Z.hom] (x : Z.left) :
    ∃ V : Z.left.Opens, x ∈ V ∧
      ∃ I : Type, Finite I ∧ Nonempty (((exteriorModuleSheaf Z q ⊗ poleLine Z c).restrict V.ι) ≅
        SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) := by
  obtain ⟨J, W, hW, eW⟩ := hI
  have hx : x ∈ ⨆ j, W j := hW.symm ▸ (show x ∈ (⊤ : Z.left.Opens) from trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨V, hV, hxV, hA, hS⟩ := StandardSmoothBasis.exists_standardSmooth_openOver_le Z (W j) ⟨x, hj⟩
  let : IsAffine (Open.AffineIsoEvaluation.openOver Z V).left := hA
  let : Algebra.IsStandardSmooth ℂ
      (Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver Z V)) := hS
  let I := Smooth.ExteriorFrames.exteriorFrameIndex (Open.AffineIsoEvaluation.openOver Z V) q
  let P := poleLine Z c
  let F := exteriorModuleSheaf Z q
  let L := idealModule c
  let u := Z.left.homOfLE hV
  let eL := Invertible.Scheme.Modules.restrictIsoOfPullbackIso L (W j) (eW j).some
  let eW' := Dual.Scheme.Modules.dualRestrictIsoOfRestrictIso L (W j) eL
  let eP : P.restrict V.ι ≅ Invertible.Scheme.Modules.unitObj V.toScheme :=
    (Scheme.Modules.restrictFunctorCongr (Z.left.homOfLE_ι hV).symm).app P ≪≫
      (Scheme.Modules.restrictFunctorComp u (W j).ι).app P ≪≫
      (Scheme.Modules.restrictFunctor u).mapIso eW' ≪≫ Scheme.Modules.restrictUnitIso u
  let B : V.toScheme.Modules := SheafOfModules.free (R := V.toScheme.ringCatSheaf) I
  let eF : F.restrict V.ι ≅ B :=
    Exterior.OpenSheaf.exteriorOpenSheafIso (Open.AffineIsoEvaluation.openInclusion Z V) q ≪≫
      (Smooth.ExteriorFrames.standardSmoothExteriorFreeIso (Open.AffineIsoEvaluation.openOver Z V) q).symm
  refine ⟨V, hxV, I, inferInstance, ⟨?_⟩⟩
  exact restrictTensor V.ι F P ≪≫
    (eF ⊗ᵢ (eP ≪≫ (TensorSections.monoidalUnitObjIso V.toScheme).symm)) ≪≫
    (ρ_ B)

include hI in
/-- The restrictive pole condition is unnecessary for uniqueness on a
dense open. The Cartier log module injects into the locally free module
of forms with a simple pole, where dense restriction is injective. -/
theorem cartierSimplePole_restrict_injective [Smooth Z.hom] [IsReduced Z.left]
    [IsLocallyNoetherian Z.left] (D : Z.left.Opens) (hD : Dense (D : Set Z.left)) (U : Z.left.Opens) :
    Function.Injective ((exteriorModuleSheaf Z q ⊗ poleLine Z c).val.map
      (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) :=
  module_restrict_injective _ (simplePole_localFrames Z c q hI) D hD U

theorem cartierLogModule_restrict_injective [Smooth Z.hom] [IsReduced Z.left]
    [IsLocallyNoetherian Z.left] (D : Z.left.Opens) (hD : Dense (D : Set Z.left)) (U : Z.left.Opens) :
    Function.Injective ((cartierLogModule Z c q hI).val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) := by
  let F := exteriorModuleSheaf Z q ⊗ poleLine Z c
  let i : cartierLogModule Z c q hI ⟶ F := kernel.ι (cartierLogObstruction Z c q hI)
  let ev := SheafOfModules.evaluation Z.left.ringCatSheaf (op U)
  have hi : Function.Injective (i.val.app (op U)) := by
    have h : Mono (ev.map i) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h
  intro a b h
  apply hi
  apply cartierSimplePole_restrict_injective Z c q hI D hD U
  let σ := (homOfLE (inf_le_right : D ⊓ U ≤ U)).op
  exact (PresheafOfModules.naturality_apply i.val σ a).symm.trans
    ((congrArg (i.val.app (op (D ⊓ U))) h).trans (PresheafOfModules.naturality_apply i.val σ b))

#print axioms cartierLogModule_restrict_injective
#print axioms cartierSimplePole_restrict_injective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

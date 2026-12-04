import MumfordUpstream.AlgebraicCartierLogKernel
import MumfordUpstream.AlgebraicConormalKernelOpenRestriction

/-! Open restriction of logarithmic forms with the Cartier pole line retained. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

local instance cartierOpenRestrictMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance cartierOpenRestrictSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev idealModule {X E : Scheme.{0}} (c : E ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule c

variable (Z : Over complexBase) {E Y E' : Scheme.{0}}
  (c : E ⟶ Z.left) (f : Y ⟶ Z.left) [IsOpenImmersion f]
  (c' : E' ⟶ Y) (u : E' ⟶ E) (H : IsPullback c' u f c)

include H in
/-- The ideal line on the open is the restriction of the ambient ideal
line, induced by the transport of the kernel of the map on functions. -/
def conormalIdealSheafOpenRestrictionIso : (idealModule c).restrict f ≅ idealModule c' :=
  (Scheme.Modules.restrictFunctor f).mapIso (conormalIdealSheafIso Z c) ≪≫
    (restrictModuleSheafificationIso f (conormalIdealPresheaf Z c)).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (conormalIdealPresheafOpenRestrictionIso Z c f c' u H) ≪≫
    (conormalIdealSheafIso (openOverComplex Z f) c').symm

private def poleEvaluation {X E : Scheme.{0}} (c : E ⟶ X)
    (h : Invertible.Scheme.Modules.IsInvertible (idealModule c)) :
    idealModule c ⊗ Dual.Scheme.Modules.dualObj (idealModule c) ≅ 𝟙_ X.Modules :=
  TensorSections.monoidalTensorObjIso _ _ ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso h ≪≫
    (TensorSections.monoidalUnitObjIso _).symm

private def compareInverseFactors {X : Scheme.{0}} {I P Q : X.Modules}
    (a : I ⊗ P ≅ 𝟙_ X.Modules) (b : I ⊗ Q ≅ 𝟙_ X.Modules) : P ≅ Q :=
  (λ_ P).symm ≪≫ (b.symm ⊗ᵢ Iso.refl P) ≪≫ (braiding I Q ⊗ᵢ Iso.refl P) ≪≫
    α_ Q I P ≪≫ (Iso.refl Q ⊗ᵢ a) ≪≫ ρ_ Q

private def restrictTensorIso {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M N : X.Modules) : (M ⊗ N).restrict f ≅ M.restrict f ⊗ N.restrict f :=
  let R := Scheme.Modules.restrictFunctor f
  let e := Scheme.Modules.restrictFunctorIsoPullback f
  R.mapIso (TensorSections.monoidalTensorObjIso M N) ≪≫
    e.app _ ≪≫
    PullbackTensorMonoidal.Scheme.Modules.pullbackTensorObjIsoOfIsOpenImmersion f M N ≪≫
    Invertible.Scheme.Modules.tensorObjCongr (e.symm.app M) (e.symm.app N) ≪≫
    (TensorSections.monoidalTensorObjIso (M.restrict f) (N.restrict f)).symm

include H in
def cartierPoleLineOpenRestrictionIso
    (h : Invertible.Scheme.Modules.IsInvertible (idealModule c))
    (h' : Invertible.Scheme.Modules.IsInvertible (idealModule c')) :
    (poleLine Z c).restrict f ≅ poleLine (openOverComplex Z f) c' := by
  let R := Scheme.Modules.restrictFunctor f
  let I := idealModule c
  let P := poleLine Z c
  let e := conormalIdealSheafOpenRestrictionIso Z c f c' u H
  let v : R.obj (𝟙_ Z.left.Modules) ≅ 𝟙_ Y.Modules :=
    R.mapIso (TensorSections.monoidalUnitObjIso Z.left) ≪≫
    Scheme.Modules.restrictUnitIso f ≪≫ (TensorSections.monoidalUnitObjIso Y).symm
  let a : idealModule c' ⊗ P.restrict f ≅ 𝟙_ Y.Modules :=
    (e.symm ⊗ᵢ Iso.refl _) ≪≫ (restrictTensorIso f I P).symm ≪≫
    R.mapIso (poleEvaluation c h) ≪≫ v
  exact compareInverseFactors a (poleEvaluation c' h')

include H in
/-- The intrinsic Cartier log sheaf commutes with restriction to an open.
The construction restricts both the conormal kernel and its pole-line twist. -/
def cartierLogModuleOpenRestrictionIso (q : ℕ)
    (h : Invertible.Scheme.Modules.IsInvertible (idealModule c))
    (h' : Invertible.Scheme.Modules.IsInvertible (idealModule c')) :
    (cartierLogModule Z c q h).restrict f ≅ cartierLogModule (openOverComplex Z f) c' q h' := by
  let R := Scheme.Modules.restrictFunctor f
  let K := (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj
    (kernel (conormalWedgePresheaf Z c q))
  let P := poleLine Z c
  let e := cartierPoleLineOpenRestrictionIso Z c f c' u H h h'
  exact R.mapIso (cartierLogModuleIsoTwistedSheafifiedKernel Z c q h) ≪≫
    restrictTensorIso f K (P ⊗ P) ≪≫
    (conormalKernelSheafOpenRestrictionIso Z c f c' u H q ⊗ᵢ
      (restrictTensorIso f P P ≪≫ (e ⊗ᵢ e))) ≪≫
    (cartierLogModuleIsoTwistedSheafifiedKernel (openOverComplex Z f) c' q h').symm

#print axioms conormalIdealSheafOpenRestrictionIso
#print axioms cartierPoleLineOpenRestrictionIso
#print axioms cartierLogModuleOpenRestrictionIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

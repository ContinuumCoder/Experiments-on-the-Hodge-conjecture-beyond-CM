import MumfordUpstream.CubicNewtonFaceCartierChart
import MumfordUpstream.CubicNewtonCartierSectionRestriction
import MumfordUpstream.CartierAffineDualTensorBijection

/-! The normalized numerator map is a bijection onto actual
Cartier logarithmic sections on every affine Newton face. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance affineCartierSectionMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) [QuasiCompact c]

local instance affineCartierSectionComplex (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

/-- A bijective native kernel unit gives a bijective comparison of
native numerators with the actual Cartier log module on the affine open. -/
theorem cartierLogAffineSectionFromNumerator_bijective (q : ℕ) (U : Z.left.affineOpens)
    (t : sectionRing Z (op U.1))
    (hI : conormalIdeal Z c (op U.1) = Ideal.span {t}) (ht : IsRegular t)
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (hU : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Z.left.ringCatSheaf.obj)).unit.app (kernel (conormalWedgePresheaf Z c q))).app (op U.1))) :
    Function.Bijective (cartierLogAffineSectionFromNumerator Z c q U t hI ht h) := by
  let p : (poleLine Z c).val.obj (op U.1) := affineCartierNormalizedDual c U t hI ht
  let K := kernel (conormalWedgePresheaf Z c q)
  let F : Z.left.Modules := (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj K
  let D := poleLine Z c
  let T := fun x : Γ(F,U.1) => TensorSections.tensorSection F (D ⊗ D) U.1 x
    (TensorSections.tensorSection D D U.1 p p)
  let G := SheafOfModules.evaluation Z.left.ringCatSheaf (op U.1)
  let e := cartierLogModuleIsoTwistedSheafifiedKernel Z c q h
  let f := conormalKernelSectionEquiv Z c q (op U.1) t hI ht
  let g := ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app K).app (op U.1)
  have hT : Function.Bijective T := affineCartierNormalizedDual_squaredTensor_bijective c F U t hI ht
  have hE : Function.Bijective (e.inv.val.app (op U.1)) :=
    ConcreteCategory.bijective_of_isIso (G.mapIso e).inv
  change Function.Bijective (e.inv.val.app (op U.1) ∘ T ∘ g ∘ f)
  exact hE.comp (hT.comp (hU.comp f.bijective))

#print axioms cartierLogAffineSectionFromNumerator_bijective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev X := witnessNewtonScheme
private abbrev I := newtonExceptionalIdeal
private abbrev Z := Over.mk (witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))

local instance newtonCartierSectionBijectiveComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- The literal Newton Cartier log sections are exactly the
normalized native logarithmic numerators in each affine face frame. -/
theorem newtonExceptionalLogSection_bijective (q : ℕ) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    Function.Bijective (newtonExceptionalLogSection q S a ha) := by
  let U : X.affineOpens := ⟨openFace S, isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩
  let t := newtonExceptionalSection S a ha
  have hI : conormalIdeal Z I.subschemeι (op U.1) = Ideal.span {t} := by
    change RingHom.ker (I.subschemeι.app U.1).hom = Ideal.span {t}
    rw [← Scheme.Hom.ker_apply I.subschemeι U, Scheme.IdealSheafData.ker_subschemeι]
    exact newtonExceptionalIdeal_face_principal S a ha
  exact cartierLogAffineSectionFromNumerator_bijective Z I.subschemeι q U t hI
    (newtonExceptionalSection_isRegular S a ha) newtonExceptionalIdeal_isInvertible
    (newtonExceptionalConormalKernelUnit_bijective q S a ha)

#print axioms newtonExceptionalLogSection_bijective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

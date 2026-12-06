import MumfordUpstream.CubicNewtonCartierSectionRestriction

/-! The comparison with actual Cartier log sections is linear over
the actual ring of functions on the affine face. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance cartierSectionLinearityMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private theorem tensorSection_add_left {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (x y : Γ(M,U)) (z : Γ(N,U)) :
    TensorSections.tensorSection M N U (x+y) z =
      TensorSections.tensorSection M N U x z + TensorSections.tensorSection M N U y z := by
  unfold TensorSections.tensorSection
  let R := X.sheaf.obj.obj (op U)
  let F := M.val ⊗ N.val
  let φ := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app F).app (op U)
  let e := (TensorSections.monoidalTensorObjIso M N).inv.val.app (op U)
  change e (φ ((x+y) ⊗ₜ[R] z)) = e (φ (x ⊗ₜ[R] z)) + e (φ (y ⊗ₜ[R] z))
  rw [TensorProduct.add_tmul, map_add, map_add]

private theorem tensorSection_smul_left {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (a : Γ(X,U)) (x : Γ(M,U)) (z : Γ(N,U)) :
    TensorSections.tensorSection M N U (a • x) z =
      a • TensorSections.tensorSection M N U x z := by
  unfold TensorSections.tensorSection
  let R := X.sheaf.obj.obj (op U)
  let a₀ : R := a
  let x₀ : M.val.obj (op U) := x
  let z₀ : N.val.obj (op U) := z
  let F := M.val ⊗ N.val
  let φ := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app F).app (op U)
  let e := (TensorSections.monoidalTensorObjIso M N).inv.val.app (op U)
  change e (φ ((a₀ • x₀) ⊗ₜ[R] z₀)) = a₀ • e (φ (x₀ ⊗ₜ[R] z₀))
  rw [← TensorProduct.smul_tmul', map_smul, map_smul]

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) [QuasiCompact c]

local instance cartierSectionLinearityComplex (U : Z.left.Opensᵒᵖ) :
    Algebra ℂ (sectionRing Z U) := specSectionScalarAlgebra Z.hom U.unop

/-- The normalized numerator-to-section map is linear over the
literal ring of functions on its affine open. -/
def cartierLogAffineSectionFromNumeratorLinear (q : ℕ) (U : Z.left.affineOpens)
    (t : sectionRing Z (op U.1)) (hI : conormalIdeal Z c (op U.1) = Ideal.span {t})
    (ht : IsRegular t)
    (h : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)) :
    logNumeratorLattice (K := ℂ) q t →ₗ[sectionRing Z (op U.1)]
      (cartierLogModule Z c q h).val.obj (op U.1) := by
  refine { toFun := cartierLogAffineSectionFromNumerator Z c q U t hI ht h
           map_add' := ?_
           map_smul' := ?_ }
  · intro w v
    unfold cartierLogAffineSectionFromNumerator cartierLogTwistedSection
    dsimp only
    rw [map_add, map_add, tensorSection_add_left, map_add]
  · intro a w
    unfold cartierLogAffineSectionFromNumerator cartierLogTwistedSection
    dsimp only
    rw [map_smul, map_smul, tensorSection_smul_left, map_smul]
    rfl

#print axioms cartierLogAffineSectionFromNumeratorLinear

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev X := witnessNewtonScheme
private abbrev Z := Over.mk (witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
private abbrev I := newtonExceptionalIdeal

local instance newtonCartierLinearityComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra Z.hom (openFace S)

/-- The actual Newton numerator-to-section map is linear on its face. -/
def newtonExceptionalLogSectionLinear (q : ℕ) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha) →ₗ[Γ(X,openFace S)]
      (newtonExceptionalLogForms q).val.obj (op (openFace S)) := by
  let V : X.affineOpens := ⟨openFace S, isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩
  let t := newtonExceptionalSection S a ha
  have hI : conormalIdeal Z I.subschemeι (op V.1) = Ideal.span {t} := by
    change RingHom.ker (I.subschemeι.app V.1).hom = Ideal.span {t}
    rw [← Scheme.Hom.ker_apply I.subschemeι V, Scheme.IdealSheafData.ker_subschemeι]
    exact newtonExceptionalIdeal_face_principal S a ha
  exact cartierLogAffineSectionFromNumeratorLinear Z I.subschemeι q V t hI
    (newtonExceptionalSection_isRegular S a ha) newtonExceptionalIdeal_isInvertible

theorem newtonExceptionalLogSectionLinear_apply (q : ℕ) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    newtonExceptionalLogSectionLinear q S a ha w = newtonExceptionalLogSection q S a ha w :=
  rfl

#print axioms newtonExceptionalLogSectionLinear_apply

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

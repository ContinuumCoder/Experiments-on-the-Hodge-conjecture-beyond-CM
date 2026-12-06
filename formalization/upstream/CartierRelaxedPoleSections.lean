import MumfordUpstream.CartierAffineSinglePoleFrame
import MumfordUpstream.CartierLogAdditionalDivisorSheaf
import Mumford.CubicNativeLogToRelaxed
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear

/-! On a common affine Cartier chart, the native relaxed numerator
is the section of the actual simple- or double-pole coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance relaxedPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Z : Over complexBase} {E G : Z.left.IdealSheafData}

attribute [local instance] sectionAlgebra

private abbrev H (I : Z.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Z.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Z I.subschemeι q hI
private abbrev P (I : Z.left.IdealSheafData) := poleLine Z I.subschemeι
private abbrev R (U : AdditionalDivisorChart Z E G) := sectionRing Z (op U.U.1)

theorem AdditionalDivisorChart.strictIdeal_kernel (U : AdditionalDivisorChart Z E G) :
    RingHom.ker (G.subschemeι.app U.U.1).hom = Ideal.span {U.g} := by
  rw [← Scheme.Hom.ker_apply G.subschemeι U.U, Scheme.IdealSheafData.ker_subschemeι]
  exact U.g_principal

/-- The actual inverse of the strict Cartier equation on this open. -/
def AdditionalDivisorChart.strictPoleFrame (U : AdditionalDivisorChart Z E G) :
    Γ(P G,U.U.1) :=
  affineCartierNormalizedDual G.subschemeι U.U U.g U.strictIdeal_kernel U.g_regular

private def tensorWithPoleFrame (M N : Z.left.Modules) (U : Z.left.Opens) (p : Γ(N,U)) :
    Γ(M,U) →ₗ[Γ(Z.left,U)] Γ(M ⊗ N,U) where
  toFun := fun x => TensorSections.tensorSection M N U x p
  map_add' x y := by
    unfold TensorSections.tensorSection
    let R := Z.left.sheaf.obj.obj (op U)
    let F := M.val ⊗ N.val
    let a := ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).unit.app F).app (op U)
    let e := (TensorSections.monoidalTensorObjIso M N).inv.val.app (op U)
    change e (a ((x+y) ⊗ₜ[R] p)) = e (a (x ⊗ₜ[R] p)) + e (a (y ⊗ₜ[R] p))
    rw [TensorProduct.add_tmul,map_add,map_add]
  map_smul' := fun a x => TensorSectionBilinear.tensorSection_smul_left M N U a x p

/-- Interpret a logarithmic numerator as a section allowing one
additional pole along the strict divisor. -/
def AdditionalDivisorChart.relaxedSimpleSections (U : AdditionalDivisorChart Z E G)
    (hE : H E) (q : ℕ) :
    logNumeratorLattice (K := ℂ) q U.t ≃ₗ[R U] Γ(L E hE q ⊗ P G,U.U.1) :=
  LinearEquiv.ofBijective
    ((tensorWithPoleFrame (L E hE q) (P G) U.U.1 U.strictPoleFrame).comp (U.base.sections hE q).toLinearMap)
    ((affineCartierNormalizedDual_tensor_bijective G.subschemeι (L E hE q)
      U.U U.g U.strictIdeal_kernel U.g_regular).comp (U.base.sections hE q).bijective)

/-- Interpret a logarithmic numerator as a section allowing two
additional poles along the strict divisor. -/
def AdditionalDivisorChart.relaxedDoubleSections (U : AdditionalDivisorChart Z E G)
    (hE : H E) (q : ℕ) :
    logNumeratorLattice (K := ℂ) q U.t ≃ₗ[R U] Γ(L E hE q ⊗ (P G ⊗ P G),U.U.1) :=
  LinearEquiv.ofBijective
    ((tensorWithPoleFrame (L E hE q) (P G ⊗ P G) U.U.1
      (TensorSections.tensorSection (P G) (P G) U.U.1 U.strictPoleFrame U.strictPoleFrame)).comp
        (U.base.sections hE q).toLinearMap)
    ((affineCartierNormalizedDual_squaredTensor_bijective G.subschemeι (L E hE q)
      U.U U.g U.strictIdeal_kernel U.g_regular).comp (U.base.sections hE q).bijective)

variable (U : AdditionalDivisorChart Z E G) (hE : H E) (hT : H (G*E))
  (ht' : IsRegular (algebraMap (R U) (hypersurfaceRing U.g) U.t))
  (hg' : IsRegular (algebraMap (R U) (hypersurfaceRing U.t) U.g))

/-- In degree four the strict logarithmic numerator is unchanged
when rewritten in the actual simple-pole coefficient. -/
def strictLogToRelaxedFourSections :
    Γ(L (G*E) hT 4,U.U.1) →ₗ[R U] Γ(L E hE 4 ⊗ P G,U.U.1) :=
  (U.relaxedSimpleSections hE 4).toLinearMap.comp
    ((strictLogToRelaxed U.base.frame 4 U.g U.t ht' hg' 0).comp (U.total.sections hT 4).symm.toLinearMap)

/-- In degree five the strict logarithmic numerator is multiplied
by one strict equation in the actual double-pole coefficient. -/
def strictLogToRelaxedFiveSections :
    Γ(L (G*E) hT 5,U.U.1) →ₗ[R U] Γ(L E hE 5 ⊗ (P G ⊗ P G),U.U.1) :=
  (U.relaxedDoubleSections hE 5).toLinearMap.comp
    ((strictLogToRelaxed U.base.frame 5 U.g U.t ht' hg' 1).comp (U.total.sections hT 5).symm.toLinearMap)

theorem strictLogToRelaxedFourSections_apply (w : logNumeratorLattice (K := ℂ) 4 (U.g*U.t)) :
    strictLogToRelaxedFourSections U hE hT ht' hg' (U.total.sections hT 4 w) =
      U.relaxedSimpleSections hE 4 (strictLogToRelaxed U.base.frame 4 U.g U.t ht' hg' 0 w) := by
  change U.relaxedSimpleSections hE 4
    (strictLogToRelaxed U.base.frame 4 U.g U.t ht' hg' 0
      ((U.total.sections hT 4).symm (U.total.sections hT 4 w))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem strictLogToRelaxedFiveSections_apply (w : logNumeratorLattice (K := ℂ) 5 (U.g*U.t)) :
    strictLogToRelaxedFiveSections U hE hT ht' hg' (U.total.sections hT 5 w) =
      U.relaxedDoubleSections hE 5 (strictLogToRelaxed U.base.frame 5 U.g U.t ht' hg' 1 w) := by
  change U.relaxedDoubleSections hE 5
    (strictLogToRelaxed U.base.frame 5 U.g U.t ht' hg' 1
      ((U.total.sections hT 5).symm (U.total.sections hT 5 w))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The actual simple- and double-pole section maps commute with
the relaxed differential in the same normalized frames. -/
theorem strictLogToRelaxedSections_comm (w : logNumeratorLattice (K := ℂ) 4 (U.g*U.t)) :
    U.relaxedDoubleSections hE 5 (nativeRelaxedDifferential U.base.frame 4 U.g U.t U.t_regular
      ((U.relaxedSimpleSections hE 4).symm (strictLogToRelaxedFourSections U hE hT ht' hg'
        (U.total.sections hT 4 w)))) =
    strictLogToRelaxedFiveSections U hE hT ht' hg'
      (U.total.sections hT 5 (nativeLogDifferential U.base.frame 4 (U.g*U.t)
        (U.g_regular.mul U.t_regular) w)) := by
  rw [strictLogToRelaxedFourSections_apply, LinearEquiv.symm_apply_apply, strictLogToRelaxedFiveSections_apply]
  exact congrArg (U.relaxedDoubleSections hE 5)
    (strictLogToRelaxed_differential U.base.frame 4 U.g U.t U.g_regular U.t_regular ht' hg' w)

#print axioms AdditionalDivisorChart.relaxedSimpleSections
#print axioms AdditionalDivisorChart.relaxedDoubleSections
#print axioms strictLogToRelaxedSections_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

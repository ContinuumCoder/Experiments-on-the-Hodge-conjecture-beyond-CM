import MumfordUpstream.CartierDualSectionRestriction
import OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule

/-! The abstract evaluation normalization is attained by an actual
section of the sheaf dual on each regular principal affine open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance idealFrameSectionCommutative (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private abbrev R {X : Scheme.{0}} (U : X.Opens) := X.ringCatSheaf.obj.obj (op U)
private abbrev L {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :=
  M.over U ⟶ SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev ev {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :=
  Evaluation.SheafOfModules.evalSection X.ringCatSheaf M U

local instance idealFrameEvaluationDualModule {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :
    Module (R U) (L M U) :=
  Dual.SheafOfModules.dualSectionsModule X.ringCatSheaf M U

private theorem exists_generatorNormalizedSheafDual {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (x : M.val.obj (op U)) (hx : ∀ y : M.val.obj (op U), ∃ a : R U, a • x = y) :
    ∃ p : L M U, ev M U p x = 1 := by
  obtain ⟨y, hy⟩ := (InvertibleEvaluation.SheafOfModules.bijective_evalSection_iso
    X.ringCatSheaf M U e).surjective (1 : R U)
  obtain ⟨a, rfl⟩ := hx y
  have he : ev M U e.hom (a • x) = a • ev M U e.hom x :=
    Evaluation.SheafOfModules.evalSection_smul_right X.ringCatSheaf M U e.hom a x
  have ha : a * ev M U e.hom x = 1 := he.symm.trans hy
  refine ⟨a • e.hom,?_⟩
  exact (Evaluation.SheafOfModules.evalSection_smul_left X.ringCatSheaf M U e.hom a x).trans ha

variable {X E : Scheme.{0}} (c : E ⟶ X) [QuasiCompact c]

private abbrev I := SchemeIdealModule.BundleCycles.schemeIdealModule c

/-- A regular principal affine equation has a genuine dual Cartier
section whose evaluation on that equation's ideal generator is one. -/
theorem exists_affineCartierNormalizedDual (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    ∃ p : L (I c) U.1, ev (I c) U.1 p (affineOpenPrincipalIdealSection c U t hI) = 1 := by
  let M := I c
  let s := affineOpenPrincipalIdealSection c U t hI
  let e := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U.1
    (affineOpenPrincipalIdealModuleIso c U t hI ht)
  apply exists_generatorNormalizedSheafDual M U.1 e s
  intro y
  let f := IdealModule.BundleCycles.schemeIdealModuleSectionLinear c U.1
  have hs : f s = t := (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply c U.1 s).trans
    (affineOpenPrincipalIdealSection_image c U t hI)
  have hy := IdealModule.BundleCycles.schemeIdealModuleSectionLinear_mem c U.1 y
  rw [hI] at hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
  refine ⟨a, (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective c U.1) ?_⟩
  change f (a • s) = f y
  rw [map_smul, hs]
  exact ha

/-- The normalized inverse of the local Cartier equation in the
actual ideal dual. -/
def affineCartierNormalizedDual (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) : L (I c) U.1 :=
  (exists_affineCartierNormalizedDual c U t hI ht).choose

theorem affineCartierNormalizedDual_evaluation (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    ev (I c) U.1 (affineCartierNormalizedDual c U t hI ht)
      (affineOpenPrincipalIdealSection c U t hI) = 1 :=
  (exists_affineCartierNormalizedDual c U t hI ht).choose_spec

#print axioms affineCartierNormalizedDual
#print axioms affineCartierNormalizedDual_evaluation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

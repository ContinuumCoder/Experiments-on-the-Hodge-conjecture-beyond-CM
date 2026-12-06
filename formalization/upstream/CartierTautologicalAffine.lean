import MumfordUpstream.NormalizedCartierUnitSection

/-! In the frame dual to a regular local equation, the tautological
section of the inverse Cartier line has that equation as coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance tautologicalAffineMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance tautologicalAffineComm (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private abbrev R {X : Scheme.{0}} (U : X.Opens) := X.ringCatSheaf.obj.obj (op U)
private abbrev L {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :=
  M.over U ⟶ SheafOfModules.unit (X.ringCatSheaf.over U)
local instance tautologicalAffineDualModule {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :
    Module (R U) (L M U) := Dual.SheafOfModules.dualSectionsModule X.ringCatSheaf M U

theorem cartierTautologicalSection_affine {X D : Scheme.{0}} (c : D ⟶ X) [QuasiCompact c]
    (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    let s := dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c)
    ((TensorSections.monoidalUnitObjIso X).inv ≫ s).val.app (op U.1) (1 : Γ(X,U.1)) =
      (show R U.1 from t) • affineCartierNormalizedDual c U t hI ht := by
  dsimp only
  rw [dualSectionOfHom_unit_app]
  let I := SchemeIdealModule.BundleCycles.schemeIdealModule c
  let i := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c
  let P := Dual.Scheme.Modules.dualObj I
  let a := affineOpenPrincipalIdealSection c U t hI
  let p := affineCartierNormalizedDual c U t hI ht
  let : IsIso p := affineCartierNormalizedDual_isIso c U t hI ht
  let E := Dual.SheafOfModules.dualTrivializationLinearEquiv X.ringCatSheaf I U.1 (asIso p)
  let r := i.over U.1
  have hp : Evaluation.SheafOfModules.evalSection X.ringCatSheaf I U.1 p a = 1 :=
    affineCartierNormalizedDual_evaluation c U t hI ht
  have hr : Evaluation.SheafOfModules.evalSection X.ringCatSheaf I U.1 r a = t := by
    rw [Evaluation.SheafOfModules.evalSection_eq,op_id,I.val.map_id]
    exact affineOpenPrincipalIdealSection_image c U t hI
  have h (z : Γ(P,U.1)) : Evaluation.SheafOfModules.evalSection X.ringCatSheaf I U.1 z a = E z := by
    have hf := InvertibleEvaluation.SheafOfModules.evalSection_factor X.ringCatSheaf I U.1 (asIso p) z a
    change _ = E z * Evaluation.SheafOfModules.evalSection X.ringCatSheaf I U.1 p a at hf
    rw [hp,mul_one] at hf
    exact hf
  change r = (show R U.1 from t) • p
  apply E.injective
  rw [map_smul,← h r,← h p,hr,hp]
  exact (mul_one t).symm

#print axioms cartierTautologicalSection_affine

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

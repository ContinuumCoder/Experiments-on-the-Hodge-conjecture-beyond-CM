import MumfordUpstream.CartierLogSheafComplex
import MumfordUpstream.OrdinaryExteriorDifferentialSections
import MumfordUpstream.ExteriorPushforwardChart
import MumfordUpstream.CubicProjectiveAbsoluteCharts
import OAI.AlgebraicGeometry.Comparison.Betti.StandardSmoothBasis
import Mumford.CubicLogInclusionDifferential

/-! The regular differential maps into the logarithmic differential
by multiplication of the native numerator by the Cartier equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open CubicProjectiveAbsoluteCharts
open CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

attribute [local instance] sectionAlgebra

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (h : H (I := I)) (q : ℕ) := cartierLogModule Z I.subschemeι q h
private abbrev P (q : ℕ) := exteriorModulePresheaf Z q
private abbrev Ω (q : ℕ) := exteriorModuleSheaf Z q
private abbrev W (U : AffineLogDifferentialChart Z I) := U.U.1
private abbrev B := Opens.IsBasis (Set.range (W (Z := Z) (I := I)))
private abbrev Adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)

theorem ordinaryFrame_bijective (U : AffineLogDifferentialChart Z I) (q : ℕ) :
    Function.Bijective (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1)) := by
  let W := U.U.1
  let : IsAffine (Open.AffineIsoEvaluation.openOver Z W).left := U.U.2
  let R := Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver Z W)
  let S := CommAlgCat.of ℂ (sectionRing Z (op W))
  let b : Basis (Fin U.frameSize) R Ω[R⁄ℂ] :=
    transportKaehlerBasis (A := R) (B := S)
      (StandardSmoothBasis.openSectionTopAlgEquiv Z W).symm U.frame
  exact nativeExteriorSection_of_affineOpen_basis_bijective q W b

private abbrev ordinaryUnit (U : AffineLogDifferentialChart Z I) (q : ℕ) :=
  ((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1)

private theorem ordinaryUnit_isIso (U : AffineLogDifferentialChart Z I) (q : ℕ) :
    IsIso (ordinaryUnit U q) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (ordinaryFrame_bijective U q)

private def regularLogOnChart_raw (U : AffineLogDifferentialChart Z I) (h : H (I := I))
    (q : ℕ) : (P (Z := Z) q).obj (op U.U.1) ⟶ (L h q).val.obj (op U.U.1) := by
  let R := Z.left.ringCatSheaf.obj.obj (op U.U.1)
  let b : (P (Z := Z) q).obj (op U.U.1) ⟶ ModuleCat.of R (logNumeratorLattice (K := ℂ) q U.t) :=
    ModuleCat.ofHom (regularLogNumerator q U.t)
  let c : ModuleCat.of R (logNumeratorLattice (K := ℂ) q U.t) ⟶ (L h q).val.obj (op U.U.1) :=
    ModuleCat.ofHom (U.sections h q).toLinearMap
  exact b ≫ c

private def regularLogOnChart (U : AffineLogDifferentialChart Z I) (h : H (I := I)) (q : ℕ) :
    (Ω (Z := Z) q).val.obj (op U.U.1) ⟶ (L h q).val.obj (op U.U.1) := by
  let : IsIso (ordinaryUnit U q) := ordinaryUnit_isIso U q
  exact inv (ordinaryUnit U q) ≫ regularLogOnChart_raw U h q

private theorem regularLogOnChart_unit (U : AffineLogDifferentialChart Z I) (h : H (I := I))
    (q : ℕ) (w : exteriorForms Z q (op U.U.1)) :
    regularLogOnChart U h q (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1) w) =
      U.sections h q (regularLogNumerator q U.t w) := by
  let : IsIso (ordinaryUnit U q) := ordinaryUnit_isIso U q
  have hcomp : ordinaryUnit U q ≫ regularLogOnChart U h q = regularLogOnChart_raw U h q := by
    unfold regularLogOnChart
    rw [IsIso.hom_inv_id_assoc]
  let E := (P (Z := Z) q).obj (op U.U.1)
  let G := (L h q).val.obj (op U.U.1)
  have he := congrArg (fun f : E ⟶ G => f (show E from w)) hcomp
  change regularLogOnChart U h q (ordinaryUnit U q w) = regularLogOnChart_raw U h q w at he
  exact he.trans (show regularLogOnChart_raw U h q w = _ from rfl)

private theorem regularLogOnChart_restrict (U V : AffineLogDifferentialChart Z I) (i : V.U.1 ≤ U.U.1)
    (h : H (I := I)) (q : ℕ) (x : (Ω (Z := Z) q).val.obj (op U.U.1)) :
    regularLogOnChart V h q ((Ω (Z := Z) q).val.map (homOfLE i).op x) =
      (L h q).val.map (homOfLE i).op (regularLogOnChart U h q x) := by
  obtain ⟨w,rfl⟩ := ordinaryFrame_bijective U q |>.surjective x
  let f := (homOfLE i).op
  let A := sectionRing Z (op U.U.1)
  let A' := sectionRing Z (op V.U.1)
  let : Algebra A A' := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ A A' := IsScalarTower.of_algebraMap_eq
    (fun z => ((sectionRestriction Z f).commutes z).symm)
  let v := sectionCoefficientExterior Z f q w
  have hR := PresheafOfModules.naturality_apply ((Adj (Z := Z)).unit.app (P (Z := Z) q)) f w
  change ((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op V.U.1) v =
    (Ω (Z := Z) q).val.map f (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1) w) at hR
  rw [← hR, regularLogOnChart_unit, regularLogOnChart_unit]
  obtain ⟨a,ha⟩ := U.transition V i
  refine (cartierLogAffineSectionFromNumerator_restrict Z I.subschemeι q U.U V.U i U.t V.t a
    U.conormal_principal U.regular V.conormal_principal V.regular h ha
    (regularLogNumerator q U.t w) (regularLogNumerator q V.t v) ?_).symm
  change coefficientExteriorMap ℂ A A' q (U.t • w) = (a : A') • (V.t • v)
  rw [map_smul, ← algebraMap_smul A', smul_smul]
  change sectionRestriction Z f U.t • coefficientExteriorMap ℂ A A' q w = _
  rw [ha, ← sectionCoefficientExterior_eq Z f q]

/-- The chart-independent inclusion of ordinary exterior forms
into the actual logarithmic module. -/
def cartierRegularNumeratorInclusion (h : H (I := I)) (hB : B (I := I)) (q : ℕ) :
    Ω (Z := Z) q ⟶ L h q :=
  ModuleSheafBasisGluing.glue W hB _ _ (fun U => regularLogOnChart U h q)
    (fun U V i x => regularLogOnChart_restrict U V i h q x)

theorem cartierRegularNumeratorInclusion_unit (h : H (I := I)) (hB : B (I := I)) (q : ℕ)
    (U : AffineLogDifferentialChart Z I) (w : exteriorForms Z q (op U.U.1)) :
    (cartierRegularNumeratorInclusion h hB q).val.app (op U.U.1)
      (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1) w) =
      U.sections h q (regularLogNumerator q U.t w) := by
  rw [cartierRegularNumeratorInclusion, ModuleSheafBasisGluing.glue_app]
  exact regularLogOnChart_unit U h q w

/-- The algebraic de Rham and logarithmic differentials commute
with the intrinsic inclusion on the actual sheaves. -/
theorem cartierRegularNumeratorInclusion_comm (h : H (I := I)) (hB : B (I := I)) (q : ℕ) :
    ordinaryExteriorDifferential Z q ≫
        (SheafOfModules.toSheaf Z.left.ringCatSheaf).map (cartierRegularNumeratorInclusion h hB (q+1)) =
      (SheafOfModules.toSheaf Z.left.ringCatSheaf).map (cartierRegularNumeratorInclusion h hB q) ≫
        cartierLogDifferentialOnBasis h q hB := by
  apply (sheafToPresheaf _ _).map_injective
  apply TopCat.Sheaf.hom_ext
    ((SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (Ω (Z := Z) q)).obj
    ((SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (L h (q+1))) hB
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨w,rfl⟩ := ordinaryFrame_bijective U q |>.surjective x
  change (cartierRegularNumeratorInclusion h hB (q+1)).val.app (op U.U.1)
      ((ordinaryExteriorDifferential Z q).hom.app (op U.U.1)
        (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1) w)) =
    (cartierLogDifferentialOnBasis h q hB).hom.app (op U.U.1)
      ((cartierRegularNumeratorInclusion h hB q).val.app (op U.U.1)
        (((Adj (Z := Z)).unit.app (P (Z := Z) q)).app (op U.U.1) w))
  rw [ordinaryExteriorDifferential_native, cartierRegularNumeratorInclusion_unit,
    cartierRegularNumeratorInclusion_unit, cartierLogDifferentialOnBasis_app,
    nativeLogDifferential_regularNumerator]

#print axioms cartierRegularNumeratorInclusion_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

import MumfordUpstream.AnalyticModuleConstantScalar
import MumfordUpstream.AnalyticCartierCochainSections

/-! Constant multiplication for the holomorphic module and for the
complex-linear holomorphic cochain has the same underlying map. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.ComplexCochainScalar
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev T := schemeComplexPoints X
private abbrev E := RegularSmoothness.NativeModel X
private abbrev R := StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev G := SheafOfModules.toSheaf.{0} (R X)
private abbrev F := sheafCompose (Opens.grothendieckTopology (T X)) (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
private abbrev M (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev K := SheafComplex.sheafComplex (E X) (T X)

private theorem analyticConstantFunction_smul_form (U : Opens (T X)) (q : ℕ)
    (s : ℂ) (x : DeRhamComplex.forms (E X) U q) :
    (show DeRhamComplex.forms (E X) U q from
      (show C^∞⟮𝓘(ℂ,E X), U; 𝓘(ℂ), ℂ⟯ from analyticConstantFunction X U s) • x) = s • x := by
  apply HolomorphicPullback.inclusion_injective q
  apply Algebra.SmoothManifoldForm.ext
  intro z
  ext v
  rfl

theorem analyticHolomorphicModuleScalar_forget (q : ℕ) (s : ℂ) :
    (G X).map (analyticModuleConstantScalar X (M X q) s) ≫
      (ModuleForget.holomorphicModuleSheafForgetIso (E X) (T X) q).hom =
    (ModuleForget.holomorphicModuleSheafForgetIso (E X) (T X) q).hom ≫
      (F X).map (complexSheafScalar (TopCat.of (T X)) (K X |>.X q) s) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let x₀ : DeRhamComplex.forms (E X) U.unop q := x
  let h := SheafSections.holomorphicSheafSectionIso (E X) (T X) U.unop q
  have ha := analyticModuleConstantScalar_apply X (M X q) s U.unop x₀
  have hb := analyticConstantFunction_smul_form X U.unop q s x₀
  let e := (ModuleForget.holomorphicModuleSheafForgetIso (E X) (T X) q).hom.hom.app U
  let y : (K X |>.X q).obj.obj U := e x
  have h₀ : y = h.hom x₀ := ModuleForget.holomorphicModuleSheafForgetIso_apply (E X) (T X) U.unop q x₀
  have h₁ := ModuleForget.holomorphicModuleSheafForgetIso_apply (E X) (T X) U.unop q (s • x₀)
  change e ((analyticModuleConstantScalar X (M X q) s).val.app U x₀) = s • y
  exact (congrArg (fun x => e x) (ha.trans hb)).trans (h₁.trans
    ((h.hom.hom.map_smul s x₀).trans (congrArg (s • ·) h₀.symm)))

#print axioms analyticHolomorphicModuleScalar_forget

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

import MumfordUpstream.AnalyticComplementImageSections
import MumfordUpstream.AnalyticPushforwardComposition

/-! The comparison from a chart image to its original chart commutes
with the actual module-to-additive section map. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom] [IsIntegral B.left] [Smooth B.hom]
    (a : A ⟶ B) := ModulePushforwardSquare.analyticHolomorphicModulePushforward a

private theorem analyticFormModule_readout_naturality (X : Over complexBase)
    [IsIntegral X.left] [Smooth X.hom] (n : ℕ) {V W : Opens (T X)} (r : op V ⟶ op W)
    (a : (Ω X n).val.obj (op V)) :
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        (((Holomorphic.SheafComplex.sheafComplex (E X) (schemeComplexPoints X)).X n).obj.map r)
        ((SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) V n).hom a) =
      (SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) W n).hom
        ((Ω X n).val.map r a) := by
  let e := ModuleForget.holomorphicModuleSheafForgetIso (E X) (schemeComplexPoints X) n
  let F := ((Holomorphic.SheafComplex.sheafComplex (E X) (schemeComplexPoints X)).X n).obj
    ⋙ forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
  have h₀ := ModuleForget.holomorphicModuleSheafForgetIso_apply (E X) (schemeComplexPoints X) V n a
  have h₁ := ModuleForget.holomorphicModuleSheafForgetIso_apply (E X) (schemeComplexPoints X) W n
    ((Ω X n).val.map r a)
  have hn := ConcreteCategory.congr_hom (e.hom.hom.naturality r) a
  exact (congrArg (F.map r) h₀.symm).trans (hn.symm.trans h₁)

variable {Y Z W : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : W ⟶ Z) (f : Z ⟶ Y) [IsOpenImmersion j.left] [IsOpenImmersion f.left]

local instance : IsOpenImmersion (j ≫ f).left :=
  inferInstanceAs (IsOpenImmersion (j.left ≫ f.left))

omit [IsOpenImmersion j.left] in
/-- Reading the analytic module comparison on sections only relabels the
literal open on the small complement. -/
theorem analyticComplementImageSections_readout (B : Opens (T Z)) (n : ℕ)
    (a : ((J (j ≫ f)).obj (Ω W n)).val.obj (op ((openImageFunctor f).obj B))) :
    let U := (openImageFunctor f).obj B
    let r := eqToHom (congrArg op (preimage_openImage f B))
    (analyticComplementImageSections j f B n).hom
      ((SheafSections.holomorphicSheafSectionIso (E W) (schemeComplexPoints W)
         (preimageOpen (j ≫ f) U) n).hom a) =
      (SheafSections.holomorphicSheafSectionIso (E W) (schemeComplexPoints W) (preimageOpen j B) n).hom
        (((J j).obj (Ω W n)).val.map r a) := by
  intro U r
  exact analyticFormModule_readout_naturality W n ((Opens.map (schemeComplexPointsFunctor.map j)).op.map r) a

#print axioms analyticComplementImageSections_readout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

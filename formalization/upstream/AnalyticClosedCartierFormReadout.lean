import MumfordUpstream.AnalyticOrdinaryCartierResidueModule
import MumfordUpstream.AnalyticClosedCochainReadout

/-! The ordinary coefficient of the analytic residue, read as a
holomorphic form on the actual closed preimage open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsIntegral D] [Smooth (i ≫ Y.hom)]
private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i rfl
local instance analyticClosedCartierIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance analyticClosedCartierSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))

theorem analyticPushedOrdinaryFormForgetIso_apply (W : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : DeRhamComplex.forms (RegularSmoothness.NativeModel (X i)) (preimageOpen (f i) W) q) :
    (analyticPushedOrdinaryFormForgetIso i q).hom.hom.app (op W) a =
      (analyticClosedHolomorphicSections (f i) W q).hom a :=
  ModuleForget.holomorphicModuleSheafForgetIso_apply (RegularSmoothness.NativeModel (X i))
    (schemeComplexPoints (X i)) (preimageOpen (f i) W) q a

theorem analyticPushedOrdinaryFormForgetIso_inv_of_eq (W : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : DeRhamComplex.forms (RegularSmoothness.NativeModel (X i)) (preimageOpen (f i) W) q)
    (z : ((analyticClosedHolomorphicCochains (f i)).X q).presheaf.obj (op W))
    (h : z = (analyticPushedOrdinaryFormForgetIso i q).hom.hom.app (op W) a) :
    (analyticClosedHolomorphicSections (f i) W q).inv z = a := by
  let e := analyticClosedHolomorphicSections (f i) W q
  have h' : z = e.hom a := h.trans (analyticPushedOrdinaryFormForgetIso_apply i W q a)
  exact (congrArg (e.inv ·) h').trans (ConcreteCategory.congr_hom e.hom_inv_id a)

#print axioms analyticPushedOrdinaryFormForgetIso_apply
#print axioms analyticPushedOrdinaryFormForgetIso_inv_of_eq

theorem analyticResidueComposedPointRange_subset {X Y : Over complexBase} (g : X ⟶ Y) :
    Set.range (schemeComplexPoints.map (analyticResidueDivisorInclusion g.left)) ⊆
      Set.range (schemeComplexPoints.map g) := by
  rintro _ ⟨p,rfl⟩
  let q : schemeComplexPoints X := Over.homMk p.left (by
    rw [← Over.w g]
    exact Over.w p)
  exact ⟨q,Over.OverMorphism.ext rfl⟩

#print axioms analyticResidueComposedPointRange_subset

theorem analyticResidueComposedPointRange_off {V X Y : Over complexBase}
    (j : V ⟶ Y) (g : X ⟶ Y)
    (h : Set.range (schemeComplexPoints.map j) = (Set.range (schemeComplexPoints.map g))ᶜ) :
    Set.range (schemeComplexPoints.map j) ⊆
      (Set.range (schemeComplexPoints.map (analyticResidueDivisorInclusion g.left)))ᶜ := by
  rw [h]
  exact Set.compl_subset_compl.mpr (analyticResidueComposedPointRange_subset g)

#print axioms analyticResidueComposedPointRange_off

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

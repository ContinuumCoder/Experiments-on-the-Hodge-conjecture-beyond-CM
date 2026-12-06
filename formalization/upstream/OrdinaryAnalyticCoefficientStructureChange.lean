import MumfordUpstream.OrdinaryAnalyticDirectCoefficient
import MumfordUpstream.AdditiveExteriorStructureChange

/-! Algebraic-to-holomorphic direct-image coefficients are unchanged
when the target structure map is expressed by an equal morphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev F (U : Scheme.{0}) := SheafOfModules.toSheaf U.ringCatSheaf
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X
private abbrev H (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  (complexSheafUnderlying (TopCat.of (schemeComplexPoints X))).obj
    ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel X)
      (TopCat.of (schemeComplexPoints X))).X q)

variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]

theorem ordinaryAnalyticDirectCoefficient_structureChange {U : Scheme.{0}}
    {s t : U ⟶ complexBase} (h : s = t) (f : X ⟶ Over.mk s) (f' : X ⟶ Over.mk t)
    (hf : f.left = f'.left) (ha : a X ≫ f'.left.base = a X ≫ f.left.base) (q : ℕ) :
    additiveExteriorStructureChange h q ≫ ordinaryAnalyticDirectCoefficient f' q ≫
      (eqToIso (congrArg (fun z => P z) ha)).hom.app (H X q) =
    ordinaryAnalyticDirectCoefficient f q := by
  cases h
  have w : f = f' := Over.OverMorphism.ext hf
  subst f'
  let c := ordinaryAnalyticDirectCoefficient f q
  change 𝟙 _ ≫ c ≫ 𝟙 _ = c
  simp only [Category.id_comp, Category.comp_id]

#print axioms ordinaryAnalyticDirectCoefficient_structureChange

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

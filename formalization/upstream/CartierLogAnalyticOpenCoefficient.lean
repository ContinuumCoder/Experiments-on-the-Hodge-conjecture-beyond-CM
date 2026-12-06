import MumfordUpstream.OrdinaryAnalyticDirectCoefficient
import MumfordUpstream.CartierLogComplementNumeratorReadout

/-! The analytic exterior coefficient of a Cartier logarithmic term
on its actual ordinary complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  (j : X ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [QuasiCompact i]
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange) (q : ℕ)

private abbrev P {A C : TopCat.{0}} (p : A ⟶ C) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} p
private abbrev F (X : Over complexBase) := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev a := Analytification.Base.analytificationMap X
private abbrev f := j.left.base
private abbrev J := cartierLogAlgebraicComplementMap j i q hI h

def cartierLogAnalyticOpenCoefficient :=
  (F Y).map (J j i hI h q) ≫ (P (f j)).map (ordinaryAnalyticExteriorUnit X q) ≫
    (additivePushforwardComposition a (f j)).hom.app _

private theorem mapRegularIntoCoefficient {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {W : D} (u : A ⟶ B) (v : B ⟶ T) (p : A ⟶ T) (e : F.obj T ⟶ W)
    (h : u ≫ v = p) : F.map u ≫ F.map v ≫ e = F.map p ≫ e := by
  rw [← F.map_comp_assoc,h]

theorem cartierLogAnalyticOpenCoefficient_comp_regular :
    (F Y).map (regularToCartierLogModule Y i q hI) ≫ cartierLogAnalyticOpenCoefficient j i hI h q =
    ordinaryAnalyticDirectCoefficient j q := by
  exact (mapRegularIntoCoefficient (F Y) (regularToCartierLogModule Y i q hI) (J j i hI h q)
    (exteriorModuleSheafToPushforward j q) _
    ((cartierLogAlgebraicComplementMap_comp_regular j i q hI h).trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct j q))).trans
    (ordinaryAnalyticDirectCoefficient_from_unit j q)

#print axioms cartierLogAnalyticOpenCoefficient_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf


import MumfordUpstream.AnalyticClosedStructureChange
import MumfordUpstream.CartierLogAnalyticOpenCoefficient

/-! The ordinary restriction of logarithmic forms on a closed divisor
depends only on its complex structure and the underlying closed square. -/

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
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X
private abbrev F (X : Over complexBase) := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev Summand (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  (analyticOrdinaryHolomorphicCochains X).X q
private abbrev j {X Y : Over complexBase} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev Inv {X : Scheme.{0}} (J : X.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev c {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) := additivePushforwardComposition f g
private abbrev τ {X Y : TopCat.{0}} {f g : X ⟶ Y} (e : f = g) := eqToIso (congrArg (fun f => P f) e)

variable {C Y W D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
  (i : C ⟶ Y) (u : D ⟶ C) [IsOpenImmersion u.left] (f : D ⟶ W) (k : T W ⟶ (TopCat.of Y.left))
  (h : j f ≫ k = (a D ≫ g u) ≫ g i)
  {I : C.left.IdealSheafData} (hI : Inv I) (hDisjoint : ∀ x : I.subscheme, I.subschemeι x ∉ u.left.opensRange)
  (q : ℕ)

def closedLogCoefficientInAmbient :
    (P (g i)).obj ((F C).obj (cartierLogModule C I.subschemeι q hI)) ⟶
      (P k).obj ((analyticClosedOrdinaryComplex f).X q) :=
  (P (g i)).map (cartierLogAnalyticOpenCoefficient u I.subschemeι hI hDisjoint q) ≫
    (c (a D ≫ g u) (g i)).hom.app (Summand D q) ≫
      (c (j f) k ≪≫ τ h).inv.app (Summand D q)

local instance closedLogStructureIntegral {Z : Scheme.{0}} [IsIntegral Z] (z : Z ⟶ complexBase) :
    IsIntegral (Over.mk z).left := inferInstanceAs (IsIntegral Z)
local instance closedLogStructureOverSmooth {X : Scheme.{0}} (a : X ⟶ complexBase) [Smooth a] :
    Smooth (Over.mk a).hom := inferInstanceAs (Smooth a)

theorem closedLogCoefficientInAmbient_structureChange
    {Z : Scheme.{0}} [IsIntegral Z] {p p' : Z ⟶ complexBase} (he : p = p') [Smooth p] [Smooth p']
    (u₀ : Over.mk p ⟶ C) (v₀ : Over.mk p' ⟶ C) [IsOpenImmersion u₀.left] [IsOpenImmersion v₀.left]
    (fu : Over.mk p ⟶ W) (fv : Over.mk p' ⟶ W) (hu : u₀.left = v₀.left) (hf : fu.left = fv.left)
    (hq : j fu ≫ k = (a (Over.mk p) ≫ g u₀) ≫ g i)
    (hq' : j fv ≫ k = (a (Over.mk p') ≫ g v₀) ≫ g i)
    (hdu : ∀ x : I.subscheme, I.subschemeι x ∉ u₀.left.opensRange)
    (hdv : ∀ x : I.subscheme, I.subschemeι x ∉ v₀.left.opensRange) :
    closedLogCoefficientInAmbient i u₀ fu k hq hI hdu q ≫
      (P k).map ((analyticClosedOrdinaryStructureIso he fu fv hf).hom.f q) =
    closedLogCoefficientInAmbient i v₀ fv k hq' hI hdv q := by
  subst p'
  have hU : u₀ = v₀ := Over.OverMorphism.ext hu
  have hF : fu = fv := Over.OverMorphism.ext hf
  subst v₀
  subst fv
  have hId : (analyticClosedOrdinaryStructureIso rfl fu fu rfl).hom.f q = 𝟙 _ := rfl
  rw [hId,(P k).map_id,Category.comp_id]

#print axioms closedLogCoefficientInAmbient_structureChange

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf


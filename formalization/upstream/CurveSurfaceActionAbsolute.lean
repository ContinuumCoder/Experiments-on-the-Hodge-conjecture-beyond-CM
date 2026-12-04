import MumfordUpstream.CurveSurfaceBettiNormalization
import MumfordUpstream.CurveSurfaceLerayShiftNormalization

/-! The shifted Leray surface action and the explicit Betti action are
identified on the ordinary cohomology of their actual total spaces. -/

namespace MumfordUpstream.CurveSurfaceActionAbsolute

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveLerayShift
open Mumford.CurveFiberStalk
open MumfordUpstream.CurveSurfaceBettiNormalization MumfordUpstream.CurveSurfaceDerivedBettiClasses
open MumfordUpstream.CurveSurfaceLerayShiftNormalization
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {T X S : TopCat.{0}} (g : T ⟶ S) (f : X ⟶ S)
  [LocallyPathConnectedSpace T] [StronglyLocallyContractibleSpace T] [MetrizableSpace T]
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (JT : InjectiveResolution (constantRationalSheaf T)) (JX : InjectiveResolution (constantRationalSheaf X))

private abbrev cS := hypercohomology_pushforwardIso g 1 (constantRationalComplex T)
private abbrev cT := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
private abbrev qS := singularCohomologyPresheafTopIso Q T 1
private abbrev qT := singularCohomologyPresheafTopIso Q X 5
private abbrev N := (hypercohomologyShiftIso S (-4) 5 1 (by decide)).app (directImageConstant g)

/-- The original Betti comparison entering the source of a surface
operation is the inverse of the shifted Leray comparison. -/
theorem surfaceSourceBettiIso_absolute :
    (qS (T := T)).inv ≫ (surfaceSourceBettiIso g JT).hom =
      (totalBettiSheafIso g JT 1).hom ≫ (cS g).inv ≫ (N g).inv := by
  have h := surfaceSourceBettiIso_eq_native_leray_shift g JT
  change (surfaceSourceBettiIso g JT).hom ≫ (N g).hom = (nativeFamilyBettiIso g JT 1).hom at h
  have h' := nativeFamilyBettiIso_absolute g JT 1
  change (nativeFamilyBettiIso g JT 1).hom ≫ (cS g).hom = (qS (T := T)).hom ≫ (totalBettiSheafIso g JT 1).hom at h'
  apply (cancel_mono ((N g).hom ≫ (cS g).hom)).mp
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [reassoc_of% h,h',(qS (T := T)).inv_hom_id_assoc,(cS g).inv_hom_id]
  exact (Category.comp_id _).symm

/-- Normalization of the surface action on absolute rational sheaf
cohomology. Both top-open maps are literal singular pullbacks. -/
theorem surfaceAction_absolute
    (u : (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ directImageConstant f) :
    (totalBettiSheafIso g JT 1).hom ≫ (cS g).inv ≫ shiftedCohomologyMap 4 1 u ≫ (cT f).hom =
      (qS (T := T)).inv ≫ (surfaceSourceBettiIso g JT).hom ≫ (rationalHypercohomology S 5).map u ≫
        (surfaceTargetBettiIso f JX).hom ≫ (qT (X := X)).hom ≫ (totalBettiSheafIso f JX 5).hom := by
  rw [reassoc_of% (surfaceSourceBettiIso_absolute g JT)]
  simp only [surfaceTargetBettiIso_absolute f JX]
  rfl

#print axioms surfaceAction_absolute

end
end MumfordUpstream.CurveSurfaceActionAbsolute

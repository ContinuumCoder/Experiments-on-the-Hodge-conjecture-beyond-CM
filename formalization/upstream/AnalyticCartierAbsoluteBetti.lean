import MumfordUpstream.AnalyticCartierConstantRestriction
import MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

/-! For the original smooth scheme complement, direct holomorphic
integration and the derived restriction to additive constants use the
same absolute Betti comparison. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (U : Over complexBase) := TopCat.of (schemeComplexPoints U)
private abbrev E (U : Over complexBase) [IsIntegral U.left] [Smooth U.hom] := RegularSmoothness.NativeModel U
private abbrev A (U : Over complexBase) := (T U).Sheaf B
private abbrev Γ (U : Over complexBase) := Sheaf.Γ (Opens.grothendieckTopology (T U)) B
local instance analyticCartierAbsDerived (U : Over complexBase) : HasDerivedCategory (A U) :=
  HasDerivedCategory.standard _
local instance analyticCartierAbsCoeffDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance analyticCartierAbsGammaAdd (U : Over complexBase) : (Γ U).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology (T U)) B).right_adjoint_additive

private abbrev Q (U : Over complexBase) := DerivedCategory.Plus.Q (C := A U)
private abbrev R (U : Over complexBase) (n : ℕ) :=
  (Γ U).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B (n : ℤ)

variable (U : Over complexBase) [IsIntegral U.left] [Smooth U.hom]
  [MetrizableSpace (T U)] [StronglyLocallyContractibleSpace (T U)] [LocallyPathConnectedSpace (T U)]

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private theorem normalization_from_augmentation {C D : Type*} [Category C] [Category D]
    {A B P : C} {Z : D} (F : C ⥤ D) (a : A ⟶ B) (b : B ≅ P) (c : A ≅ P)
    (u : F.obj A ⟶ Z) (v : F.obj B ⟶ Z) (h : a ≫ b.hom = c.hom) (hv : F.map a ≫ v = u) :
    F.map (b.hom ≫ c.inv) ≫ u = v := by
  have ha : a = c.hom ≫ b.inv := by rw [← h,Category.assoc,b.hom_inv_id,Category.comp_id]
  let : IsIso a := by rw [ha]; infer_instance
  apply (cancel_epi (F.map a)).mp
  rw [← F.map_comp_assoc,← Category.assoc a b.hom,h,c.hom_inv_id,F.map_id,Category.id_comp,hv]

/-- Taking derived global sections of the scheme-complement comparison
recovers the actual additive holomorphic Betti readout. -/
theorem ordinaryHolomorphicComplexConstantIso_Betti (n : ℕ) :
    (R U n).map ((ordinaryHolomorphicComplexConstantIso U).hom ≫ (Q U).map (constantCochainPlusIso U).inv) ≫
      (absoluteStandardComplexBettiIso (T U) n).hom =
      (R U n).map ((Q U).map (holomorphicUnderlyingPositiveIso (T U) (E U)).inv) ≫
        (additiveHolomorphicBettiIso (T U) (E U) n).hom := by
  exact normalization_from_augmentation (R U n) _ (ordinaryHolomorphicComplexConstantIso U)
    ((Q U).mapIso (constantCochainPlusIso U)) _ _ (standardAugmentation_comparison U)
    ((Category.assoc _ _ _).symm.trans (additiveHolomorphicConstantAugmentation_Betti (T U) (E U) n))

#print axioms ordinaryHolomorphicComplexConstantIso_Betti

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

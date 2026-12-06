import MumfordUpstream.AnalyticResidueTermBoundaryRemoval

/-! Read the ordinary Cartier residue before and after forgetting
the analytic structure-ring action. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1900000

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
private abbrev R := StructureMorphism.analyticHolomorphicStructureSheaf Y
private abbrev M := SheafOfModules.toSheaf.{0} (R (Y := Y))
local instance moduleResidueOrdinaryIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance moduleResidueOrdinarySmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward (f i)
private abbrev P₀ := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map (f i))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

variable {E : Y.left.IdealSheafData}
  (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (h : E.comap i = ⊤)

private abbrev S := analyticCartierResidueSequenceOnStrict (Y := Y) (i := i) hT hD q hB hE hA

/-- The normalized Cartier residue remains linear over holomorphic
functions when the divisor target is read in ordinary forms. -/
def analyticOrdinaryCartierResidueModule :
    (S i hT hD q hB hE hA).X₂ ⟶ (P i).obj (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (X i) q) :=
  (S i hT hD q hB hE hA).g ≫ (analyticCartierResidueTermEmptyBoundaryModuleRemoval i hT hD q hB hE hA h).hom

abbrev analyticPushedOrdinaryFormForgetIso :=
  (P₀ i).mapIso (ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel (X i))
    (schemeComplexPoints (X i)) q)

theorem analyticOrdinaryCartierResidueModule_forget :
    M.map (analyticOrdinaryCartierResidueModule i hT hD q hB hE hA h) ≫
        (analyticPushedOrdinaryFormForgetIso i q).hom =
      M.map (S i hT hD q hB hE hA).g ≫ (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA h).hom := by
  let a := (S i hT hD q hB hE hA).g
  let b := (analyticCartierResidueTermEmptyBoundaryModuleRemoval i hT hD q hB hE hA h).hom
  let c := (analyticPushedOrdinaryFormForgetIso i q).hom
  change M.map (a ≫ b) ≫ c = M.map a ≫ M.map b ≫ c
  exact (congrArg (· ≫ c) (M.map_comp a b)).trans (Category.assoc _ _ _)

#print axioms analyticOrdinaryCartierResidueModule_forget

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

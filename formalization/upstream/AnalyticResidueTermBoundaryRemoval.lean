import MumfordUpstream.AnalyticUnitBoundaryRemoval

/-! Ordinary coefficients on the closed target of the analytic Cartier residue row. -/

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
set_option maxHeartbeats 2400000

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance residueTermStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance residueTermStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev P₀ := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map (f i))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

abbrev analyticResidueDivisorOver := X i
abbrev analyticResidueDivisorInclusion := f i

/-- The Cartier residue target before forgetting the holomorphic module
structure, with the unit boundary removed. -/
abbrev analyticCartierResidueTermEmptyBoundaryModuleRemoval {E : Y.left.IdealSheafData}
    (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
    (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
    (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
    (h : E.comap i = ⊤) :
    (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).X₃ ≅
      (ModulePushforwardSquare.analyticHolomorphicModulePushforward (f i)).obj
        (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (X i) q) :=
  analyticPushforwardEmptyBoundaryModuleRemoval (f i) hD h q

/-- Read the actual closed residue row in ordinary holomorphic forms when
the remaining Cartier divisor on the target is the unit ideal. -/
def analyticCartierResidueTermEmptyBoundaryRemoval {E : Y.left.IdealSheafData}
    (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
    (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
    (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
    (h : E.comap i = ⊤) :
    M.obj (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).X₃ ≅
      (P₀ i).obj ((analyticOrdinaryHolomorphicCochains (X i)).X q) :=
  analyticPushforwardEmptyBoundaryRemoval (f i) hD h q

#print axioms analyticCartierResidueTermEmptyBoundaryRemoval
#print axioms analyticCartierResidueTermEmptyBoundaryModuleRemoval

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

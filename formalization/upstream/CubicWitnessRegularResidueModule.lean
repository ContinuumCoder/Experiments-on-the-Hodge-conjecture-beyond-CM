import MumfordUpstream.CubicWitnessRegularResidueMorphisms
import MumfordUpstream.AnalyticOrdinaryCartierResidueModule

/-! The ordinary analytic residue on the regular witness is linear over
holomorphic functions. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev E : Y.left.IdealSheafData := ⊤

open CubicAlgebraicAmbient in
local instance residueModuleAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueModuleNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance residueModuleIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance residueModuleDivisorSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)

private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev e (n : ℕ) :=
  analyticOrdinaryCartierResidueModule (Y := Y) i (E := E)
    witnessRegularResidueTotal_isInvertible witnessRegularResidueBoundary_isInvertible n
    witnessRegularCartierResidueBasis (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis
    (Scheme.IdealSheafData.comap_top i)

/-- The actual Cartier residue as an analytic module morphism. -/
def witnessRegularAnalyticResidueModule (n : ℕ) :=
  (witnessRegularResidueLogCoefficientIso n).inv ≫ e n

#print axioms witnessRegularAnalyticResidueModule

theorem witnessRegularAnalyticResidue_module (n : ℕ) :
    witnessRegularAnalyticResidue n = M.map (witnessRegularAnalyticResidueModule n) ≫
      (analyticPushedOrdinaryFormForgetIso (Y := Y) i n).hom := by
  let o := (witnessRegularResidueLogCoefficientIso n).inv
  let c := (analyticPushedOrdinaryFormForgetIso (Y := Y) i n).hom
  have h := analyticOrdinaryCartierResidueModule_forget (Y := Y) i (E := E)
    witnessRegularResidueTotal_isInvertible witnessRegularResidueBoundary_isInvertible n
    witnessRegularCartierResidueBasis (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis
    (Scheme.IdealSheafData.comap_top i)
  exact (witnessRegularAnalyticResidue_factors n).trans
    ((congrArg (M.map o ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (M.map_comp o (e n)).symm)))

#print axioms witnessRegularAnalyticResidue_module

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

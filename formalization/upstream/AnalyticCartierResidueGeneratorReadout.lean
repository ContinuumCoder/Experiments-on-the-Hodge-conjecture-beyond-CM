import MumfordUpstream.AnalyticCartierResidueOrdinaryUnit

/-! On an adapted affine chart, the normalized analytic residue of a
realized algebraic numerator is the ordinary realization of its
strict numerator divided by the unit boundary equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]
  {E : Y.left.IdealSheafData}

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance ordinaryResidueGeneratorIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance ordinaryResidueGeneratorSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (h : E.comap i = ⊤)

theorem analyticCartierOrdinaryResidue_apply_chartNumerator
    (Z : CartierCrossingSectionChart Y i E)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y Z.U.1)
    (u : Γ((X i).left,i ⁻¹ᵁ Z.U.1)ˣ)
    (hu : closedSectionAlgebraMap Y i Z.U.1 Z.c.t = (u : Γ((X i).left,i ⁻¹ᵁ Z.U.1)))
    (w : logNumeratorLattice (K := ℂ) (q+1) (Z.c.g*Z.c.t)) :
    (M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
        (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA h).hom).hom.app (op V)
      (analyticUnitOnZariskiOpen Y Z.U.1 V hV (Z.additional.total.sections hT (q+1) w)) =
      closedOrdinaryUnitReadout (X := X i) q (i ⁻¹ᵁ Z.U.1) (preimageOpen (f i) V)
        (preimageOpen_le_analyticOpen Y (f i) Z.U.1 V hV)
        (nativeExteriorSection (X i) q (i ⁻¹ᵁ Z.U.1)
          (((u⁻¹ : Γ((X i).left,i ⁻¹ᵁ Z.U.1)ˣ) : Γ((X i).left,i ⁻¹ᵁ Z.U.1)) •
            (affineClosedResidueNumerator Y i Z.U Z.c Z.g_conormal q w).val)) := by
  apply analyticCartierResidueTermEmptyBoundaryRemoval_apply i hT hD q hB hE hA h
  exact (cartierResidueSheafMap_app hT hD q hB (Sum.inl Z) _).trans
    ((Z.residue_apply hT hD q w).trans
      (affineClosedResidueSection_unit Y i Z.U Z.c Z.g_conormal E Z.t_principal hD q w u hu))

#print axioms analyticCartierOrdinaryResidue_apply_chartNumerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

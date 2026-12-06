import MumfordUpstream.CartierCrossingPrincipalNumerator
import MumfordUpstream.AnalyticCartierResidueGeneratorReadout

/-! The normal contraction readout can be written directly on a
principal Cartier numerator when the auxiliary equation is one. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
private abbrev E : Y.left.IdealSheafData := ⊤
local instance principalReadoutStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance principalReadoutStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification Y

variable (hI : Inv i.ker) (hT : Inv (i.ker*E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

private abbrev I₀ := (cartierLogTargetIdealIso hI hT (Scheme.IdealSheafData.mul_top i.ker).symm (q+1)).hom
private abbrev ρ := M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
  (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i)).hom

theorem analyticCartierOrdinaryResidue_principalNumerator (U : CartierCrossingSectionChart Y i E)
    (ht : U.c.t = 1) (V : Opens (schemeComplexPoints Y))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)
    (w : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :
    (M.map (L.map (I₀ i hI hT q)) ≫ ρ i hT hD q hB hE hA).hom.app (op V)
        (analyticUnitOnZariskiOpen Y U.U.1 V hV (U.principalChart.sections hI (q+1) w)) =
      closedOrdinaryUnitReadout (X := X i) q (i ⁻¹ᵁ U.U.1) (preimageOpen (f i) V)
        (preimageOpen_le_analyticOpen Y (f i) U.U.1 V hV)
        (nativeExteriorSection (X i) q (i ⁻¹ᵁ U.U.1)
          (affineClosedResidueNumerator Y i U.U U.c U.g_conormal q
            (U.principalNumeratorToUnitCrossing ht (q+1) w)).val) := by
  let w' := U.principalNumeratorToUnitCrossing ht (q+1) w
  let r := I₀ i hI hT q
  let s := U.principalChart.sections hI (q+1) w
  let a := analyticUnitOnZariskiOpen Y U.U.1 V hV s
  have h₁ := analyticUnitOnZariskiOpen_naturality Y r U.U.1 V hV s
  have h₂ := U.principalNumerator_section ht (q+1) hI hT w
  have hu : closedSectionAlgebraMap Y i U.U.1 U.c.t = (1 : Γ((X i).left,i ⁻¹ᵁ U.U.1)) := by
    rw [ht,map_one]
  have hR := analyticCartierOrdinaryResidue_apply_chartNumerator i hT hD q hB hE hA
    (Scheme.IdealSheafData.comap_top i) U V hV (1 : Γ((X i).left,i ⁻¹ᵁ U.U.1)ˣ) hu w'
  change (ρ i hT hD q hB hE hA).hom.app (op V) ((L.map r).val.app (op V) a) = _
  rw [h₁,h₂]
  simpa only [inv_one,Units.val_one,one_smul] using hR

#print axioms analyticCartierOrdinaryResidue_principalNumerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

import MumfordUpstream.AnalyticCartierResidueUnit
import MumfordUpstream.AnalyticResidueTermBoundaryRemoval
import MumfordUpstream.AnalyticEmptyBoundaryUnitReadout
import MumfordUpstream.AffineCrossingMeridianResidueSection

/-! The normalized analytic residue on an algebraic section is the
ordinary realization of its algebraic residue. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]
  {E : Y.left.IdealSheafData}

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance ordinaryResidueStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance ordinaryResidueStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (h : E.comap i = ⊤)

theorem analyticCartierResidueTermEmptyBoundaryRemoval_apply
    (U : Y.left.Opens) (V : Opens (schemeComplexPoints Y))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U)
    (a : (cartierLogModule Y (i.ker*E).subschemeι (q+1) hT).val.obj (op U))
    (b : (exteriorModuleSheaf (X i) q).val.obj (op (i ⁻¹ᵁ U)))
    (hb : (cartierResidueSheafMap hT hD q hB).val.app (op U) a =
      (regularToCartierLogModule (X i) (E.comap i).subschemeι q hD).val.app (op (i ⁻¹ᵁ U)) b) :
    (M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
      (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA h).hom).hom.app (op V)
        (analyticUnitOnZariskiOpen Y U V hV a) =
      closedOrdinaryUnitReadout (X := X i) q (i ⁻¹ᵁ U) (preimageOpen (f i) V)
        (preimageOpen_le_analyticOpen Y (f i) U V hV) b := by
  let t := (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA h).hom.hom.app (op V)
  let s := (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g.val.app (op V)
  change t (s (analyticUnitOnZariskiOpen Y U V hV a)) = _
  have hs := analyticCartierResidueSequenceOnStrict_apply_unitOnZariskiOpen
    hT hD q hB hE hA U V hV a
  change s (analyticUnitOnZariskiOpen Y U V hV a) = _ at hs
  erw [hs,hb]
  exact analyticPushforwardEmptyBoundaryRemoval_apply_regularUnit (f i) hD h q (i ⁻¹ᵁ U) V _ b

#print axioms analyticCartierResidueTermEmptyBoundaryRemoval_apply

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The positive meridian reads as the unit in the ordinary closed target,
including the normalization of its unit Cartier equation. -/
theorem analyticCartierOrdinaryResidue_apply_meridian
    (Z : CartierCrossingSectionChart Y i E)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y Z.U.1)
    (u : Γ((X i).left,i ⁻¹ᵁ Z.U.1)ˣ)
    (hu : closedSectionAlgebraMap Y i Z.U.1 Z.c.t = (u : Γ((X i).left,i ⁻¹ᵁ Z.U.1))) :
    (M.map (analyticCartierResidueSequenceOnStrict hT hD 0 hB hE hA).g ≫
        (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD 0 hB hE hA h).hom).hom.app (op V)
      (analyticUnitOnZariskiOpen Y Z.U.1 V hV
        (Z.additional.total.sections hT 1 (nativeLogMeridian (Z.c.g*Z.c.t)))) =
      closedOrdinaryUnitReadout (X := X i) 0 (i ⁻¹ᵁ Z.U.1) (preimageOpen (f i) V)
        (preimageOpen_le_analyticOpen Y (f i) Z.U.1 V hV)
        (nativeExteriorSection (X i) 0 (i ⁻¹ᵁ Z.U.1) (closedMeridianUnit Y i Z.U)) := by
  apply analyticCartierResidueTermEmptyBoundaryRemoval_apply i hT hD 0 hB hE hA h
  let w := nativeLogMeridian (Z.c.g*Z.c.t)
  exact (cartierResidueSheafMap_app hT hD 0 hB (Sum.inl Z) _).trans
    ((Z.residue_apply hT hD 0 w).trans
      (affineClosedResidueSection_meridian_of_isUnit Y i Z.U Z.c Z.g_conormal E Z.t_principal hD u hu))

#print axioms analyticCartierOrdinaryResidue_apply_meridian

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

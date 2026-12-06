import MumfordUpstream.AnalyticCartierResidueSequence
import MumfordUpstream.AnalyticUnitOnZariskiOpen

/-! The actual analytified Cartier residue on an algebraic unit
section is the unit section of its actual algebraic residue. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i] {E : Y.left.IdealSheafData}

private abbrev InvertibleIdeal {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev X := Over.mk (i ≫ Y.hom)
private def f : X (i := i) ⟶ Y := Over.homMk i

variable [IsIntegral D] [Smooth (i ≫ Y.hom)]

local instance strictIntegral : IsIntegral (X (i := i)).left := inferInstanceAs (IsIntegral D)
local instance strictSmooth : Smooth (X (i := i)).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
local instance strictClosed : IsClosedImmersion (f (i := i)).left := inferInstanceAs (IsClosedImmersion i)

variable (hT : InvertibleIdeal (i.ker * E)) (hD : InvertibleIdeal (E.comap i)) (q : ℕ)
  (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : InvertibleIdeal E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

private abbrev M := cartierLogModule (X (i := i)) (E.comap i).subschemeι q hD

theorem analyticCartierResidueSequenceOnStrict_apply_unitOn (V : Opens (schemeComplexPoints Y))
    (a : (cartierLogModule Y (i.ker * E).subschemeι (q+1) hT).val.obj (op ⊤)) :
    (analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional).g.val.app (op V)
        (analyticUnitSectionOn Y V a) =
      analyticUnitSectionOn (X (i := i)) (preimageOpen (f (i := i)) V)
        (show (M hD q).val.obj (op ⊤) from (cartierResidueSheafMap hT hD q hBasis).val.app (op ⊤) a) := by
  let ρ := cartierResidueSheafMap hT hD q hBasis
  let L := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
  let u := ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso (f (i := i))
  change (u.hom.app (M hD q)).val.app (op V) ((L.map ρ).val.app (op V) (analyticUnitSectionOn Y V a)) = _
  rw [analyticUnitSectionOn_naturality]
  exact analyticUnitSectionOn_closedPushforward (f (i := i)) (M hD q) V (ρ.val.app (op ⊤) a)

theorem analyticCartierResidueSequenceOnStrict_apply_unitOnZariskiOpen (U : Y.left.Opens)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U)
    (a : (cartierLogModule Y (i.ker * E).subschemeι (q+1) hT).val.obj (op U)) :
    (analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional).g.val.app (op V)
        (analyticUnitOnZariskiOpen Y U V hV a) =
      analyticUnitOnZariskiOpen (X (i := i)) (i ⁻¹ᵁ U) (preimageOpen (f (i := i)) V)
        (preimageOpen_le_analyticOpen Y (f (i := i)) U V hV)
        (show (M hD q).val.obj (op (i ⁻¹ᵁ U)) from (cartierResidueSheafMap hT hD q hBasis).val.app (op U) a) := by
  let ρ := cartierResidueSheafMap hT hD q hBasis
  let L := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
  let u := ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso (f (i := i))
  change (u.hom.app (M hD q)).val.app (op V)
      ((L.map ρ).val.app (op V) (analyticUnitOnZariskiOpen Y U V hV a)) = _
  rw [analyticUnitOnZariskiOpen_naturality]
  exact analyticUnitOnZariskiOpen_pushforwardComparison Y (f (i := i)) (M hD q) U V hV (ρ.val.app (op U) a)

theorem analyticCartierResidueSequenceOnStrict_apply_affineNumerator
    (Z : CartierCrossingSectionChart Y i E)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y Z.U.1)
    (a : Mumford.Cubic.logNumeratorLattice (K := ℂ) (q+1) (Z.c.g*Z.c.t)) :
    (analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional).g.val.app (op V)
        (analyticUnitOnZariskiOpen Y Z.U.1 V hV (Z.additional.total.sections hT (q+1) a)) =
      analyticUnitOnZariskiOpen (X (i := i)) (i ⁻¹ᵁ Z.U.1) (preimageOpen (f (i := i)) V)
        (preimageOpen_le_analyticOpen Y (f (i := i)) Z.U.1 V hV)
        (Z.strictChart.sections hD q (affineClosedResidueNumerator Y i Z.U Z.c Z.g_conormal q a)) := by
  rw [analyticCartierResidueSequenceOnStrict_apply_unitOnZariskiOpen]
  apply congrArg (analyticUnitOnZariskiOpen (X (i := i)) (i ⁻¹ᵁ Z.U.1) (preimageOpen (f (i := i)) V)
    (preimageOpen_le_analyticOpen Y (f (i := i)) Z.U.1 V hV))
  exact (cartierResidueSheafMap_app hT hD q hBasis (Sum.inl Z) _).trans (Z.residue_apply hT hD q a)

#print axioms analyticCartierResidueSequenceOnStrict_apply_unitOn
#print axioms analyticCartierResidueSequenceOnStrict_apply_affineNumerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

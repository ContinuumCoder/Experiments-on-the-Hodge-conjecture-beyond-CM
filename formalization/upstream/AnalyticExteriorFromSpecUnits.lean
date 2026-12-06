import MumfordUpstream.AnalyticUnitFromSpecRestriction
import MumfordUpstream.AnalyticCartierComplementAdjunction
import MumfordUpstream.AnalyticExteriorUnitSections
import MumfordUpstream.AnalyticOpenAdjointComposition

/-! The native holomorphic pullback of a Zariski exterior section
through its affine chart is its literal affine numerator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.AnalyticPoleComplementMap
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

attribute [local instance] sectionAlgebra

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev K (Z : Over complexBase) (q : ℕ) := exteriorModuleSheaf Z q
private abbrev H (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  Analytification.Term.analytifiedExteriorHolomorphicIso Z q
private abbrev F (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom] {U : Y.left.Opens} (hU : IsAffineOpen U)

private abbrev A := Γ(Y.left,U)
private abbrev Z := affineComplexScheme (A (U := U))
variable [IsIntegral (Z (U := U)).left] [Smooth (Z (U := U)).hom]

private abbrev f := overAffineFromSpec Y hU
private abbrev s (q : ℕ) := (Exterior.OpenSheaf.exteriorOpenSheafIso (f hU) q).hom
private abbrev a (q : ℕ) := (analytificationRestrictIso (f hU)).hom.app (K Y q)
private abbrev d := analyticOpenModuleRestrictionAdjunction (f hU)

private theorem holomorphicPullback_chartAdjunction (q : ℕ) :
    (d hU).homEquiv _ _ (a hU q ≫ (L (Z (U := U))).map (s hU q) ≫ (H (Z (U := U)) q).hom) =
      (H Y q).hom ≫ holomorphicExteriorToPushforward (f hU) q := by
  rw [← analyticPoleComplementMap_openAdjunct (f hU) (K Y q) q (s hU q),
    exteriorModuleSheafToPushforward_eq_openAdjunct, analyticPoleComplementMap_ordinary_pullback]

theorem holomorphicPullback_fromSpecUnit
    (B : Opens (schemeComplexPoints (Z (U := U))))
    (hB : (openImageFunctor (f hU)).obj B ≤ Open.AffineIsoEvaluation.analyticOpen Y U)
    (q : ℕ) (w : ⋀[(A (U := U))]^q Ω[(A (U := U))⁄ℂ]) :
    let V := (openImageFunctor (f hU)).obj B
    let z := analyticUnitOnZariskiOpen Y U V hB (nativeExteriorSection Y q U w)
    (F (Z (U := U)) q).val.map (eqToHom (congrArg op (preimage_openImage (f hU) B)))
      ((holomorphicExteriorToPushforward (f hU) q).val.app (op V) ((H Y q).hom.val.app (op V) z)) =
        nativeExteriorRealizationOn (Z (U := U)) B q (affineOrdinaryExteriorSection (A (U := U)) q w) := by
  intro V z
  let m := nativeExteriorSection Y q U w
  let t := (fromSpecModuleSectionsEquiv hU (K Y q)).symm m
  let C := (Z (U := U))
  let g := a hU q ≫ (L C).map (s hU q) ≫ (H C q).hom
  have hAdj := analyticOpenModuleAdjoint_apply_openImage (f hU) g B z
  rw [holomorphicPullback_chartAdjunction hU q] at hAdj
  change (F C q).val.map (eqToHom (congrArg op (preimage_openImage (f hU) B)))
    ((holomorphicExteriorToPushforward (f hU) q).val.app (op V) ((H Y q).hom.val.app (op V) z)) =
    (H C q).hom.val.app (op B) (((L C).map (s hU q)).val.app (op B) ((a hU q).val.app (op B) z)) at hAdj
  have h₁ := analytificationRestrictIso_apply_affineUnit_onImage Y hU (K Y q) B hB m
  have h₂ := analyticUnitSectionOn_naturality C (s hU q) B t
  have h₃ := nativeExteriorSection_fromSpec Y hU q w
  have h₄ := analytifiedExteriorHolomorphicIso_apply_unitOn C B q (affineOrdinaryExteriorSection (A (U := U)) q w)
  exact hAdj.trans ((congrArg (fun a => (H C q).hom.val.app (op B) (((L C).map (s hU q)).val.app (op B) a)) h₁).trans
    ((congrArg (fun a => (H C q).hom.val.app (op B) a) (h₂.trans
      (congrArg (analyticUnitSectionOn C B) h₃))).trans h₄))

#print axioms holomorphicPullback_fromSpecUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

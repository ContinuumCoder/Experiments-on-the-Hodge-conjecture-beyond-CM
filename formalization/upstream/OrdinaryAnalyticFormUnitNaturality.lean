import MumfordUpstream.AnalyticOrdinaryComplementMap

/-! Ordinary exterior forms and their native holomorphic realizations
have the same pullback through the analytification square. -/

namespace MumfordUpstream.AnalyticPoleComplementMap

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev π (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleDirectImage Z
private abbrev Ω (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q
private abbrev Ωa (Z : Over complexBase) (q : ℕ) := exteriorModuleSheaf Z q

def ordinaryAnalyticFormUnit (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :
    Ωa Z q ⟶ (π Z).obj (Ω Z q) :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction Z).unit.app (Ωa Z q) ≫
    (π Z).map (Analytification.Term.analytifiedExteriorHolomorphicIso Z q).hom

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) (q : ℕ)

theorem ordinaryAnalyticFormUnit_naturality :
    ordinaryAnalyticFormUnit Y q ≫ (π Y).map (holomorphicExteriorToPushforward f q) ≫
        (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f).inv.app (Ω X q) =
      exteriorModuleSheafToPushforward f q ≫
        (Scheme.Modules.pushforward f.left).map (ordinaryAnalyticFormUnit X q) := by
  let r := exteriorModuleSheafToPushforward f q
  let η := (StructureMorphism.holomorphicModuleAnalytificationAdjunction Y).unit.app (Ωa Y q)
  let e := (Analytification.Term.analytifiedExteriorHolomorphicIso Y q).hom
  let a := holomorphicExteriorToPushforward f q
  let b := (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f).app (Ω X q)
  have h := analyticPoleComplementMap_normalization f (Ωa Y q) q r
  rw [analyticPoleComplementMap_ordinary_pullback f q,(π Y).map_comp,← Category.assoc] at h
  change (η ≫ (π Y).map e) ≫ (π Y).map a ≫ b.inv = _
  rw [← Category.assoc,h]
  let u := (Scheme.Modules.pushforward f.left).map (ordinaryAnalyticFormUnit X q)
  change (r ≫ u ≫ b.hom) ≫ b.inv = r ≫ u
  rw [Category.assoc r,Category.assoc u,b.hom_inv_id]
  exact congrArg (r ≫ ·) (Category.comp_id u)

#print axioms ordinaryAnalyticFormUnit_naturality

end
end MumfordUpstream.AnalyticPoleComplementMap

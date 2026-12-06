import MumfordUpstream.AnalyticOpenModuleRestrictionUnit
import MumfordUpstream.AnalyticUnitOnZariskiOpen
import MumfordUpstream.AnalyticOpenAdjointSections

/-! The analytification of an algebraic module restriction carries
the literal unit section to the unit section on the open chart. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev a (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z
private abbrev d := analyticOpenModuleRestrictionAdjunction f
private abbrev F := openImageFunctor f
private abbrev OP (Z : Over complexBase) (W : Z.left.Opens) :=
  Open.AffineIsoEvaluation.analyticOpen Z W

private theorem openImage_sub (U : Y.left.Opens) (V : Opens (schemeComplexPoints X))
    (hV : V ≤ OP X (f.left ⁻¹ᵁ U)) : (F f).obj V ≤ OP Y U := by
  rintro z ⟨x,hx,rfl⟩
  exact hV hx

theorem analytificationRestrictIso_apply_unitOnOpenImage (M : Y.left.Modules)
    (U : Y.left.Opens) (V : Opens (schemeComplexPoints X))
    (hV : V ≤ OP X (f.left ⁻¹ᵁ U)) (z : M.val.obj (op U)) :
    ((analytificationRestrictIso f).hom.app M).val.app (op V)
        (analyticUnitOnZariskiOpen Y U ((F f).obj V) (openImage_sub f U V hV) z) =
      analyticUnitOnZariskiOpen X (f.left ⁻¹ᵁ U) V hV
        (((Scheme.Modules.restrictAdjunction f.left).unit.app M).val.app (op U) z) := by
  let B := OP Y U
  let W := preimageOpen f B
  let e := (analytificationRestrictIso f).hom.app M
  let hImage : (F f).obj W ≤ B := fun _ hz => by
    obtain ⟨x,hx,rfl⟩ := hz
    exact hx
  let h' : V ≤ W := hV
  let k : op W ⟶ op V := (homOfLE h').op
  let u := ((a Y).unit.app M).val.app (op U) z
  let v := ((Scheme.Modules.restrictAdjunction f.left).unit.app M).val.app (op U) z
  let A := (L Y).obj M
  let C := (L X).obj (M.restrict f.left)
  have hUnit : ((d f).unit.app A).val.app (op B) u =
      A.val.map (homOfLE hImage).op u := analyticOpenModuleRestrictionAdjunction_unit_apply f A B u
  have h := analytificationRestrictIso_unit_sections f M U z
  change e.val.app (op W) (((d f).unit.app A).val.app (op B) u) =
    ((moduleAnalytificationPushforwardUnit f).app (M.restrict f.left)).val.app (op U) v at h
  have hw := congrArg (fun t => C.val.map k t) h
  have hn := PresheafOfModules.naturality_apply e.val k (A.val.map (homOfLE hImage).op u)
  rw [hUnit] at hw
  change e.val.app (op V) (A.val.map ((F f).map k.unop).op (A.val.map (homOfLE hImage).op u)) =
    C.val.map k (e.val.app (op W) (A.val.map (homOfLE hImage).op u)) at hn
  have hc : A.val.map ((F f).map k.unop).op (A.val.map (homOfLE hImage).op u) =
      A.val.map (homOfLE (openImage_sub f U V hV)).op u := by
    rw [← PresheafOfModules.map_comp_apply]
    congr 2
  rw [hc] at hn
  have hv := moduleAnalytificationPushforwardUnit_sections f (M.restrict f.left) U v
  exact hn.trans (hw.trans (congrArg (fun t => C.val.map k t) hv))

#print axioms analytificationRestrictIso_apply_unitOnOpenImage

end
end MumfordUpstream.AnalyticOpenModuleRestriction

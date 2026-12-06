import MumfordUpstream.AnalyticOpenModuleRestriction

/-! The chart adjunction reads an actual section on the open image. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev Ox := StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev Oy := StructureMorphism.analyticHolomorphicStructureSheaf Y
private abbrev P := Opens.map (schemeComplexPointsFunctor.map f)
private abbrev F := openImageFunctor f
private abbrev L := analyticOpenModuleRestriction f
private abbrev d := analyticOpenModuleRestrictionAdjunction f
private abbrev R := ModulePushforwardSquare.analyticHolomorphicModulePushforward f

omit [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom] in
theorem preimage_openImage (V : Opens (schemeComplexPoints X)) :
    (P f).obj ((F f).obj V) = V := by
  ext x
  change (∃ y, y ∈ V ∧ schemeComplexPoints.map f y = schemeComplexPoints.map f x) ↔ x ∈ V
  constructor
  · rintro ⟨y,hy,h⟩
    exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f).injective h ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

variable {M : SheafOfModules.{0} Oy} {N : SheafOfModules.{0} Ox}
  (m : (L f).obj M ⟶ N) (V : Opens (schemeComplexPoints X))

/-- On a chart, the mate of a morphism of restricted analytic modules is
the original morphism, under the canonical identification of opens. -/
theorem analyticOpenModuleAdjoint_apply_openImage
    (a : M.val.obj (op ((F f).obj V))) :
    let e := eqToHom (congrArg op (preimage_openImage f V))
    N.val.map e (((d f).homEquiv _ _ m).val.app (op ((F f).obj V)) a) =
      m.val.app (op V) a := by
  intro e
  let U := (F f).obj V
  let W := (P f).obj U
  let h := @IsOpenMap.adjunction _ _ (schemeComplexPointsFunctor.map f)
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f).isOpenMap
  have hNat := ConcreteCategory.congr_hom (m.val.naturality e)
    (((d f).unit.app M).val.app (op U) a)
  change m.val.app (op V) (M.val.map ((F f).map e.unop).op
      (((d f).unit.app M).val.app (op U) a)) =
    N.val.map e (m.val.app (op W) (((d f).unit.app M).val.app (op U) a)) at hNat
  rw [(d f).homEquiv_unit]
  change N.val.map e (m.val.app (op W) (((d f).unit.app M).val.app (op U) a)) = _
  rw [← hNat, analyticOpenModuleRestrictionAdjunction_unit_apply f M U a]
  have hId : (h.counit.app U).op ≫ ((F f).map e.unop).op = 𝟙 (op U) :=
    Subsingleton.elim _ _
  change m.val.app (op V) (M.val.map ((F f).map e.unop).op
    (M.val.map (h.counit.app U).op a)) = _
  let M₀ := (PresheafOfModules.toPresheaf _).obj M.val
  have hMap : M₀.map (h.counit.app U).op ≫ M₀.map ((F f).map e.unop).op = 𝟙 (M₀.obj (op U)) :=
    (M₀.map_comp _ _).symm.trans ((congrArg M₀.map hId).trans (M₀.map_id _))
  exact congrArg (m.val.app (op V)) (ConcreteCategory.congr_hom hMap a)

#print axioms preimage_openImage
#print axioms analyticOpenModuleAdjoint_apply_openImage

end
end MumfordUpstream.AnalyticOpenModuleRestriction


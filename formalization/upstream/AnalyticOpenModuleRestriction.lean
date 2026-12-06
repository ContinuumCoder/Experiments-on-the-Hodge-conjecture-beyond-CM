import MumfordUpstream.AnalyticModulePullbackComparison
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.HolomorphicEmbeddingRestriction

/-! On an open immersion, native analytic module inverse image is ordinary
restriction to the open image, with its actual restriction on sections. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticModulePullbackComparison
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Open.HolomorphicEmbeddingRestriction.Constructions
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev T (Z : Over complexBase) := schemeComplexPoints Z
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev F := schemeComplexPoints.map f
private abbrev G := Opens.map (schemeComplexPointsFunctor.map f)
private abbrev O (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf Z

omit [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom] in
private theorem openEmbedding : Topology.IsOpenEmbedding (F f) :=
  schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f

def openImageFunctor : Opens (T X) ⥤ Opens (T Y) :=
  @Topology.IsOpenEmbedding.functor _ _ (schemeComplexPointsFunctor.map f) (openEmbedding f)

local instance openImage_isContinuous :
    (openImageFunctor f).IsContinuous (Opens.grothendieckTopology (schemeComplexPoints X))
      (Opens.grothendieckTopology (schemeComplexPoints Y)) :=
  (openEmbedding f).functor_isContinuous

private abbrev hj := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map
  f ω

omit [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom] in
private theorem image_le_range (V : Opens (T X)) :
    ((openImageFunctor f).obj V : Set (T Y)) ⊆ Set.range (F f) :=
  Set.image_subset_range _ _

private def inverseOnOpen (V : Opens (T X)) : (openImageFunctor f).obj V → V := fun x =>
  let a := restrictedHomeomorph (F f) (hj f) (openEmbedding f) ((openImageFunctor f).obj V)
    (image_le_range f V)
  ⟨(a.symm x).val, by
    obtain ⟨y,hy,he⟩ := x.property
    have hf : F f (a.symm x).val = x.val :=
      (restrictedHomeomorph_val _ _ _ _ _ _).symm.trans (congrArg Subtype.val (a.apply_symm_apply x))
    exact (openEmbedding f).injective (hf.trans he.symm) ▸ hy⟩

private theorem inverseOnOpen_value (V : Opens (T X)) (x : (openImageFunctor f).obj V) :
    F f (inverseOnOpen f V x).val = x.val := by
  let a := restrictedHomeomorph (F f) (hj f) (openEmbedding f) ((openImageFunctor f).obj V)
    (image_le_range f V)
  exact (restrictedHomeomorph_val _ _ _ _ _ _).symm.trans (congrArg Subtype.val (a.apply_symm_apply x))

private theorem inverseOnOpen_analytic (V : Opens (T X)) :
    ContMDiff 𝓘(ℂ, E Y) 𝓘(ℂ, E X) ∞ (inverseOnOpen f V) := by
  apply (OAI.AlgebraicGeometry.ComplexPoints.Analytic.RegularLocusComplement.contMDiff_intoOpen_iff
    V (inverseOnOpen f V) ∞).mp
  let a := restrictedHomeomorph (F f) (hj f) (openEmbedding f) ((openImageFunctor f).obj V)
    (image_le_range f V)
  have ha := restrictedHomeomorph_symm_analytic (F f) (hj f) (openEmbedding f)
    ((openImageFunctor f).obj V) (image_le_range f V)
    (OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicOpenDifferential.mfderiv_nativeScheme_openImmersion_bijective f)
  exact (contMDiff_subtype_val.comp ha).of_le (by simp)

private def inverseOpenStructureMapComponent (V : Opens (T X)) :
    C^∞⟮𝓘(ℂ, E X), V; 𝓘(ℂ), ℂ⟯ →+* C^∞⟮𝓘(ℂ, E Y), (openImageFunctor f).obj V; 𝓘(ℂ), ℂ⟯ :=
  { toFun := fun a => a.comp ⟨inverseOnOpen f V,inverseOnOpen_analytic f V⟩
    map_one' := by ext; rfl
    map_mul' := by intros; ext; rfl
    map_zero' := by ext; rfl
    map_add' := by intros; ext; rfl }

private def inverseOpenStructureMap :
    O X ⟶ ((openImageFunctor f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology (T X)) (Opens.grothendieckTopology (T Y))).obj (O Y) where
  hom.app V := RingCat.ofHom (inverseOpenStructureMapComponent f V.unop)
  hom.naturality {U V} k := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ContMDiffMap.ext
    intro x
    let a' : C^∞⟮𝓘(ℂ,E X), U.unop; 𝓘(ℂ),ℂ⟯ := a
    change a' ⟨(inverseOnOpen f V.unop x).val,
      k.unop.le (inverseOnOpen f V.unop x).property⟩ =
      a' (inverseOnOpen f U.unop ⟨x.val, ((openImageFunctor f).map k.unop).le x.property⟩)
    apply congrArg a'
    apply Subtype.ext
    apply (openEmbedding f).injective
    exact (inverseOnOpen_value f V.unop x).trans
      (inverseOnOpen_value f U.unop ⟨x.val,((openImageFunctor f).map k.unop).le x.property⟩).symm

def analyticOpenModuleRestriction :
    SheafOfModules.{0} (O Y) ⥤ SheafOfModules.{0} (O X) :=
  SheafOfModules.pushforward (F := openImageFunctor f) (inverseOpenStructureMap f)

/-- A holomorphic scalar on the affine open expressed on its image in the ambient scheme. -/
abbrev scalarOnOpenImage (V : Opens (T X))
    (a : C^∞⟮𝓘(ℂ,E X), V; 𝓘(ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℂ,E Y), (openImageFunctor f).obj V; 𝓘(ℂ), ℂ⟯ :=
  inverseOpenStructureMapComponent f V a

theorem scalarOnOpenImage_apply (V : Opens (T X))
    (a : C^∞⟮𝓘(ℂ,E X), V; 𝓘(ℂ), ℂ⟯) (x : V) :
    scalarOnOpenImage f V a ⟨F f x.val,⟨x.val,x.property,rfl⟩⟩ = a x := by
  let y : (openImageFunctor f).obj V := ⟨F f x.val,⟨x.val,x.property,rfl⟩⟩
  exact congrArg a (Subtype.ext ((openEmbedding f).injective (inverseOnOpen_value f V y)))

theorem analyticOpenModuleRestriction_smul (M : SheafOfModules.{0} (O Y))
    (V : Opens (T X)) (a : C^∞⟮𝓘(ℂ,E X), V; 𝓘(ℂ), ℂ⟯)
    (z : ((analyticOpenModuleRestriction f).obj M).val.obj (op V)) :
    let b : M.val.obj (op ((openImageFunctor f).obj V)) := z
    (show M.val.obj (op ((openImageFunctor f).obj V)) from a • z) =
      scalarOnOpenImage f V a • b :=
  rfl

#print axioms scalarOnOpenImage_apply
#print axioms analyticOpenModuleRestriction_smul

private def openSiteAdj : openImageFunctor f ⊣ G f :=
  @IsOpenMap.adjunction _ _ (schemeComplexPointsFunctor.map f) (openEmbedding f).isOpenMap

def analyticOpenModuleRestrictionAdjunction :
    analyticOpenModuleRestriction f ⊣ ModulePushforwardSquare.analyticHolomorphicModulePushforward f := by
  refine @SheafOfModules.pushforwardPushforwardAdj _ _ _ _ _ _ (openImageFunctor f) (G f)
    _ _ (openImage_isContinuous f) (ModulePushforwardSquare.holomorphicSchemeMapSite_continuous f)
    (openSiteAdj f) (inverseOpenStructureMap f)
    (ModulePushforwardSquare.analyticHolomorphicStructurePullback f) ?_ ?_
  · apply NatTrans.ext
    funext V
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ContMDiffMap.ext
    intro x
    let a' : C^∞⟮𝓘(ℂ,E Y), V.unop; 𝓘(ℂ),ℂ⟯ := a
    let W := (G f).obj V.unop
    change a' ⟨x.val, ((openSiteAdj f).counit.app V.unop).le x.property⟩ =
      a' ⟨F f (inverseOnOpen f W x).val,(inverseOnOpen f W x).property⟩
    apply congrArg a'
    exact Subtype.ext (inverseOnOpen_value f _ _).symm
  · apply NatTrans.ext
    funext V
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ContMDiffMap.ext
    intro x
    let a' : C^∞⟮𝓘(ℂ,E X), V.unop; 𝓘(ℂ),ℂ⟯ := a
    let z : (openImageFunctor f).obj V.unop := ⟨F f x.val,⟨x.val,x.property,rfl⟩⟩
    change a' (inverseOnOpen f V.unop z) = a' x
    apply congrArg a'
    apply Subtype.ext
    apply (openEmbedding f).injective
    exact inverseOnOpen_value f V.unop z

theorem analyticOpenModuleRestrictionAdjunction_unit_apply
    (M : SheafOfModules.{0} (O Y)) (V : Opens (T Y)) (m : M.val.obj (op V)) :
    ((analyticOpenModuleRestrictionAdjunction f).unit.app M).val.app (op V) m =
      M.val.map ((openSiteAdj f).counit.app V).op m := rfl

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z

def analytificationRestrictIso :
    L Y ⋙ analyticOpenModuleRestriction f ≅ Scheme.Modules.restrictFunctor f.left ⋙ L X :=
  Adjunction.leftAdjointUniq ((adj Y).comp (analyticOpenModuleRestrictionAdjunction f))
    (((Scheme.Modules.restrictAdjunction f.left).comp (adj X)).ofNatIsoRight
      (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f))

theorem analytificationRestrictIso_hom_adjunct (M : Y.left.Modules) :
    (analyticOpenModuleRestrictionAdjunction f).homEquiv _ _ ((analytificationRestrictIso f).hom.app M) =
      (L Y).map ((Scheme.Modules.restrictAdjunction f.left).unit.app M) ≫
        (moduleAnalytificationPushforwardComparison f).app (M.restrict f.left) := by
  let a := Scheme.Modules.restrictAdjunction f.left
  let b := adj X
  let c := adj Y
  let d := analyticOpenModuleRestrictionAdjunction f
  let s := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f
  let e := analytificationRestrictIso f
  let M' := M.restrict f.left
  apply (c.homEquiv _ _).injective
  have h₁ := Adjunction.homEquiv_leftAdjointUniq_hom_app (c.comp d) ((a.comp b).ofNatIsoRight s) M
  change c.homEquiv _ _ (d.homEquiv _ _ (e.hom.app M)) = _ at h₁
  refine h₁.trans ?_
  rw [c.homEquiv_naturality_left, c.homEquiv_unit]
  have hc : c.unit.app ((Scheme.Modules.pushforward f.left).obj M') ≫
      (StructureMorphism.holomorphicModuleDirectImage Y).map
        ((moduleAnalytificationPushforwardComparison f).app M') =
      (moduleAnalytificationPushforwardUnit f).app M' :=
    moduleAnalytificationPushforwardComparison_unit f M'
  have ha : ((a.comp b).ofNatIsoRight s).unit.app M =
      a.unit.app M ≫ (Scheme.Modules.pushforward f.left).map (b.unit.app M') ≫
        s.hom.app ((L X).obj M') := Category.assoc _ _ _
  exact ha.trans (congrArg (fun k => a.unit.app M ≫ k) hc.symm)

#print axioms analyticOpenModuleRestrictionAdjunction_unit_apply
#print axioms analytificationRestrictIso
#print axioms analytificationRestrictIso_hom_adjunct

end
end MumfordUpstream.AnalyticOpenModuleRestriction

import MumfordUpstream.FibreComponentCover
import MumfordUpstream.FamilyGlobalCupLocalSystem
import MumfordUpstream.ConstantModuleAcyclic
import Mumford.CurveCompactImage

/-! The actual zero-degree direct image is the constant coefficient
direct image from the finite covering of fibre components. -/

namespace MumfordUpstream

open CategoryTheory Limits Opposite Set TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveCompactImage
open Mumford.FiberBettiStalk Mumford.ConstantModuleAcyclic
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where
  map_add := rfl

variable {X S : TopCat.{0}} (f : X ⟶ S)

private abbrev V (U : Opens S) := (Opens.map f).obj U
private abbrev W (U : Opens S) := (Opens.map (fibreComponentProjection f)).obj U

private theorem constant_on_componentMap_fibres (U : Opens S) (a : LocallyConstant (V f U) ℚ)
    {x y : V f U} (h : fibreComponentOpenMap f U x = fibreComponentOpenMap f U y) : a x = a y := by
  have h' : fibreComponentMap f x.val = fibreComponentMap f y.val := congrArg Subtype.val h
  let s := f x.val
  have hs : f y.val = s := (congrArg Sigma.fst h').symm
  let x₀ : fiberSpace f s := ⟨x.val,rfl⟩
  let y₀ : fiberSpace f s := ⟨y.val,hs⟩
  have hc : (⟨s,⟦x₀⟧⟩ : FibreComponents f) = ⟨s,⟦y₀⟧⟩ :=
    (fibreComponentMap_apply f x₀).symm.trans (h'.trans (fibreComponentMap_apply f y₀))
  have hComp : (x₀ : ConnectedComponents (fiberSpace f s)) = y₀ :=
    eq_of_heq ((Sigma.ext_iff.mp hc).2)
  have hsU : s ∈ U := x.property
  let j : C(fiberSpace f s, V f U) :=
    ⟨fun z => ⟨z.val,show f z.val ∈ U from z.property.symm ▸ hsU⟩,continuous_subtype_val.subtype_mk _⟩
  exact (LocallyConstant.comap j a).apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp hComp) (mem_connectedComponent (x := y₀))

private def componentSectionMap (U : Opens S) :
    LocallyConstant (W f U) ℚ →ₗ[ℚ] LocallyConstant (V f U) ℚ where
  toFun := LocallyConstant.comap (fibreComponentOpenMap f U)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem componentSectionMap_bijective (U : Opens S) :
    Function.Bijective (componentSectionMap f U) := by
  let j := fibreComponentOpenMap f U
  let h := fibreComponentOpenMap_isQuotientMap f U
  constructor
  · intro a b hab
    ext z
    obtain ⟨x,rfl⟩ := h.surjective z
    exact congrArg (fun a : LocallyConstant (V f U) ℚ => a x) hab
  · intro a
    choose p hp using h.surjective
    let g : W f U → ℚ := a ∘ p
    have hg (x : V f U) : g (j x) = a x :=
      constant_on_componentMap_fibres f U a (hp (j x))
    let _ : TopologicalSpace ℚ := ⊥
    let _ : DiscreteTopology ℚ := ⟨rfl⟩
    have hC : Continuous g := h.continuous_iff.mpr (by
      have ha := (IsLocallyConstant.iff_continuous a).mp a.isLocallyConstant
      exact ha.congr (fun x => (hg x).symm))
    refine ⟨⟨g,(IsLocallyConstant.iff_continuous _).mpr hC⟩,?_⟩
    exact LocallyConstant.ext hg

/-- The ordinary constant direct image equals the one from the
connected-component covering, by descent of locally constant functions. -/
def componentCoverConstantDirectImageIso :
    (rationalSheafPushforward (fibreComponentProjection f)).obj
      (constantRationalSheaf (TopCat.of (FibreComponents f))) ≅
    (rationalSheafPushforward f).obj (constantRationalSheaf X) := by
  let Y := TopCat.of (FibreComponents f)
  let F := rationalSheafPushforward (fibreComponentProjection f)
  let G := rationalSheafPushforward f
  let F₀ := F.obj (coefficientLocallyConstantSheaf Q Y)
  let G₀ := G.obj (coefficientLocallyConstantSheaf Q X)
  let e : F₀.1 ≅ G₀.1 :=
    NatIso.ofComponents
      (fun U => (LinearEquiv.ofBijective (componentSectionMap f U.unop)
        (componentSectionMap_bijective f U.unop)).toModuleIso)
      (fun _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl)
  let φ := sheafToPresheaf (Opens.grothendieckTopology S) R
  let e₀ : F₀ ≅ G₀ := φ.preimageIso (show φ.obj F₀ ≅ φ.obj G₀ from e)
  exact F.mapIso (constantModuleIso Y Q) ≪≫ e₀ ≪≫ (G.mapIso (constantModuleIso X Q)).symm

/-- In degree zero the actual derived direct image agrees with the
ordinary direct image, by the lower-bound derived-unit comparison. -/
def ordinaryDegreeZeroDirectImageIso :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 0).obj (directImageConstant f) ≅
      (rationalSheafPushforward f).obj (constantRationalSheaf X) := by
  let F := rationalSheafPushforward f
  let A := constantRationalSheaf X
  let C := RationalSheaves X
  let D := RationalSheaves S
  let K : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj A, ⟨0,inferInstance⟩⟩
  let L : CochainComplex.Plus D := ⟨(CochainComplex.singleFunctor D 0).obj (F.obj A), ⟨0,inferInstance⟩⟩
  let e : F.mapCochainComplexPlus.obj K ≅ L :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let L' := (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj A)
  let K' := (DerivedCategory.Plus.singleFunctor C 0).obj A
  let FL := F.rightDerivedFunctorPlus
  let _ : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction R f).isRightAdjoint
  let _ : K.obj.IsStrictlyGE (0 : ℤ) := by dsimp [K]; infer_instance
  let u := H.map (F.rightDerivedFunctorPlusUnit.app K)
  let _ : IsIso u := derivedUnit_isIso_at_lowerBound F K 0
  let Q' := DerivedCategory.Plus.Q (C := D)
  let e' : Q'.obj L ≅ L' := Iso.refl _
  let h : H.obj L' ≅ F.obj A :=
    (DerivedCategory.homologyFunctor D 0).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso D 0).app (F.obj A)) ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).app (F.obj A)
  let i : H.obj (FL.obj K') ≅ H.obj (directImageConstant f) := Iso.refl _
  exact i.symm ≪≫ (asIso u).symm ≪≫ H.mapIso (Q'.mapIso e ≪≫ e') ≪≫ h

/-- The sheafified ordinary degree-zero Betti presheaf is the actual
degree-zero direct image from the covering of components. -/
def componentCoverBettiSheafZeroIso
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) :
    (presheafToSheaf (Opens.grothendieckTopology S) R).obj (fiberBettiPresheaf f 0) ≅
      (rationalSheafPushforward (fibreComponentProjection f)).obj
        (constantRationalSheaf (TopCat.of (FibreComponents f))) :=
  (sourceBettiSheafIso f I).symm ≪≫
    (((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 0).shiftIso (-4 : ℤ) 4 0 (by decide)).app
      (directImageConstant f)) ≪≫
    ordinaryDegreeZeroDirectImageIso f ≪≫ (componentCoverConstantDirectImageIso f).symm

#print axioms componentCoverConstantDirectImageIso
#print axioms componentCoverBettiSheafZeroIso

end

end MumfordUpstream


import MumfordUpstream.SupportedInjectiveCohomologyDeck
import MumfordUpstream.CubicSupportBetti

/-! # Deck pullback on sections of the supported injective resolution -/

namespace MumfordUpstream.SupportedInjectiveSectionsDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open MumfordUpstream.CubicSupportBetti MumfordUpstream.SingularResolutionDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SupportedSingularCohomologySheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance addDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

private theorem globalSections_map_eq_of_flasque_target {X : TopCat.{0}}
    {K L : CochainComplex.Plus (ASh X)} {f g : K ⟶ L}
    (i : ℤ) [L.obj.IsStrictlyGE i] (hL : ∀ n, (L.obj.X n).IsFlasque)
    (h : (DerivedCategory.Plus.Q (C := ASh X)).map f = DerivedCategory.Plus.Q.map g) :
    (DerivedCategory.Plus.Q (C := Ab)).map ((Γ X).mapCochainComplexPlus.map f) =
      DerivedCategory.Plus.Q.map ((Γ X).mapCochainComplexPlus.map g) := by
  let F := Γ X
  let u := F.rightDerivedFunctorPlusUnit.app L
  let : IsIso u := globalUnit_isIso_of_flasque L i hL
  apply (cancel_mono u).mp
  exact (F.rightDerivedFunctorPlusUnit.naturality f).trans
    ((congrArg (F.rightDerivedFunctorPlusUnit.app K ≫ ·) (congrArg F.rightDerivedFunctorPlus.map h)).trans
      (F.rightDerivedFunctorPlusUnit.naturality g).symm)

variable {X Y : TopCat.{0}} (e : X ≅ Y) (V : Opens Y)

private abbrev W := (Opens.map e.hom).obj V
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom

local instance pushforwardAdditive : (P e).Additive where
  map_add := by intros; rfl

private abbrev f (X : TopCat.{0}) (hX : ContractibleNeighborhoodBasis X) (V : Opens X) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX V

private abbrev evalAll (X : TopCat.{0}) := (Γ X).mapHomologicalComplex (.up ℤ)

/-- On global sections, the actual supported singular-to-injective comparison
intertwines both geometric deck actions on cohomology. -/
theorem supportedSingularToInjectiveSectionsDeck_square (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis Y) (n : ℤ) :
    homologyMap ((evalAll Y).map (f Y hY V)) n ≫
        homologyMap ((evalAll Y).map (supportedInjectiveDeckPullback e V).hom) n =
      homologyMap ((evalAll Y).map (supportedSingularDeckPullback e V).hom) n ≫
        homologyMap ((evalAll X).map (f X hX (W e V))) n := by
  let K : CochainComplex.Plus (ASh Y) := ⟨supportedSingularComplex Y V, ⟨0, inferInstance⟩⟩
  let L : CochainComplex.Plus (ASh Y) := ⟨supportedInjectiveComplex Y V, ⟨0, inferInstance⟩⟩
  let u : K ⟶ L := ⟨f Y hY V⟩
  let v := supportedInjectiveDeckPullback e V
  let a := supportedSingularDeckPullback e V
  let g := f X hX (W e V)
  let b := ((P e).mapCochainComplexPlus).map
      (show (⟨supportedSingularComplex X (W e V), ⟨0, inferInstance⟩⟩ : CochainComplex.Plus (ASh X)) ⟶
        ⟨supportedInjectiveComplex X (W e V), ⟨0, inferInstance⟩⟩ from ⟨g⟩)
  let Q := DerivedCategory.Plus.Q (C := ASh Y)
  let QA := DerivedCategory.Plus.Q (C := Ab)
  let G := (Γ Y).mapCochainComplexPlus
  let H := DerivedCategory.Plus.homologyFunctor Ab n
  let T := DerivedCategory.homologyFunctorFactors Ab n
  let M := ((P e).mapHomologicalComplex (.up ℤ)).obj (supportedInjectiveComplex X (W e V))
  let : CochainComplex.IsStrictlyGE M 0 := inferInstance
  have hM (i : ℤ) : (M.X i).IsFlasque := by
    let I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
    let : (I.X i).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
    letI : (sheafSectionsSupportedOutside X (W e V) |>.obj (I.X i)).IsFlasque :=
      FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X (W e V) (I.X i)
    exact TopCat.Sheaf.IsFlasque.pushforward_isFlasque ((sheafSectionsSupportedOutside X (W e V)).obj (I.X i)) e.hom
  have ht : Q.map (u ≫ v) = Q.map (a ≫ b) := by
    rw [Q.map_comp, Q.map_comp]
    exact supportedDeckPullback_square e V hX hY
  have he : QA.map (G.map (u ≫ v)) = QA.map (G.map (a ≫ b)) :=
    @globalSections_map_eq_of_flasque_target Y _ _ (u ≫ v) (a ≫ b) 0
      (show CochainComplex.IsStrictlyGE M 0 from inferInstance) hM ht
  have h₁ : H.map (QA.map (G.map (u ≫ v))) ≫ T.hom.app ((evalAll Y).obj M) =
      T.hom.app ((evalAll Y).obj K.obj) ≫ homologyMap (G.map (u ≫ v)).hom n :=
    T.hom.naturality (G.map (u ≫ v)).hom
  have h₂ : H.map (QA.map (G.map (a ≫ b))) ≫ T.hom.app ((evalAll Y).obj M) =
      T.hom.app ((evalAll Y).obj K.obj) ≫ homologyMap (G.map (a ≫ b)).hom n :=
    T.hom.naturality (G.map (a ≫ b)).hom
  have h : homologyMap (G.map (u ≫ v)).hom n = homologyMap (G.map (a ≫ b)).hom n :=
    (cancel_epi (T.hom.app ((evalAll Y).obj K.obj))).mp (h₁.symm.trans
      ((congrArg (fun t => H.map t ≫ T.hom.app ((evalAll Y).obj M)) he).trans h₂))
  let hG := HomologicalComplex.homologyFunctor Ab (.up ℤ) n
  have hb : (G.map b).hom = (evalAll X).map g := rfl
  calc
    _ = hG.map ((G.map u).hom ≫ (G.map v).hom) := (hG.map_comp _ _).symm
    _ = hG.map (G.map (u ≫ v)).hom := by rw [G.map_comp]; rfl
    _ = hG.map (G.map (a ≫ b)).hom := h
    _ = hG.map ((G.map a).hom ≫ (G.map b).hom) := by rw [G.map_comp]; rfl
    _ = _ := (hG.map_comp _ _).trans (congrArg (fun t => hG.map (G.map a).hom ≫ hG.map t) hb)

#print axioms supportedSingularToInjectiveSectionsDeck_square

end

end MumfordUpstream.SupportedInjectiveSectionsDeck

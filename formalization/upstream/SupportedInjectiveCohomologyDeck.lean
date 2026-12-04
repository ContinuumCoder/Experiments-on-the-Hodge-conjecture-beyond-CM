import MumfordUpstream.SupportedSingularSheafDeck

/-! # The geometric deck action on the supported injective cohomology sheaves -/

namespace MumfordUpstream.SupportedInjectiveCohomologyDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open MumfordUpstream.SingularResolutionDeck MumfordUpstream.SectionCohomologyPushforward
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularSheafDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev I (X : TopCat.{0}) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X

/-- The supported injective resolution of the additive rational constant sheaf. -/
abbrev supportedInjectiveComplex (X : TopCat.{0}) (V : Opens X) :=
  ((sheafSectionsSupportedOutside X V).mapHomologicalComplex (.up ℤ)).obj (I X)

/-- Every open neighborhood contains a contractible open neighborhood. -/
abbrev ContractibleNeighborhoodBasis (X : TopCat.{0}) :=
  ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V

private abbrev f (X : TopCat.{0}) (hX : ContractibleNeighborhoodBasis X) (V : Opens X) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX V

variable {X Y : TopCat.{0}} (e : X ≅ Y) (V : Opens Y) (n : ℕ)

private abbrev W := (Opens.map e.hom).obj V
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom

local instance pushforwardAdditive : (P e).Additive where
  map_add := by intros; rfl

/-- The supported injective deck pullback on the cohomology sheaf, normalized
using exact homeomorphic direct image. -/
def supportedInjectiveCohomologyDeck : (supportedInjectiveComplex Y V).homology (n : ℤ) ⟶
    (P e).obj ((supportedInjectiveComplex X (W e V)).homology (n : ℤ)) :=
  homologyMap (supportedInjectiveDeckPullback e V).hom (n : ℤ) ≫
    (pushforwardCohomologyIso e (supportedInjectiveComplex X (W e V)) (n : ℤ)).hom

/-- The normalized singular-to-injective comparison intertwines the
geometric supported deck maps on the actual cohomology sheaves. -/
theorem supportedSingularToInjectiveCohomologyDeck_square (hX : ContractibleNeighborhoodBasis X)
    (hY : ContractibleNeighborhoodBasis Y) :
    homologyMap (f Y hY V) (n : ℤ) ≫ supportedInjectiveCohomologyDeck e V n =
      supportedCohomologyDeck V n e ≫ (P e).map (homologyMap (f X hX (W e V)) (n : ℤ)) := by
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
  let H := DerivedCategory.Plus.homologyFunctor (ASh Y) (n : ℤ)
  let T := DerivedCategory.homologyFunctorFactors (ASh Y) (n : ℤ)
  let M := ((P e).mapHomologicalComplex (.up ℤ)).obj (supportedInjectiveComplex X (W e V))
  have ht : Q.map (u ≫ v) = Q.map (a ≫ b) := by
    rw [Q.map_comp, Q.map_comp]
    exact supportedDeckPullback_square e V hX hY
  have h₁ : H.map (Q.map (u ≫ v)) ≫ T.hom.app M =
      T.hom.app K.obj ≫ homologyMap (u ≫ v).hom (n : ℤ) :=
    T.hom.naturality (u ≫ v).hom
  have h₂ : H.map (Q.map (a ≫ b)) ≫ T.hom.app M =
      T.hom.app K.obj ≫ homologyMap (a ≫ b).hom (n : ℤ) :=
    T.hom.naturality (a ≫ b).hom
  have he : homologyMap (u ≫ v).hom (n : ℤ) = homologyMap (a ≫ b).hom (n : ℤ) := by
    apply (cancel_epi (T.hom.app K.obj)).mp
    rw [← h₁, ← h₂, ht]
  let gI := (pushforwardCohomologyIso e (supportedInjectiveComplex X (W e V)) (n : ℤ)).hom
  let gS := (pushforwardCohomologyIso e (supportedSingularComplex X (W e V)) (n : ℤ)).hom
  have hn : homologyMap b.hom (n : ℤ) ≫ gI =
      gS ≫ (P e).map (homologyMap g (n : ℤ)) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ (n : ℤ)).map g) (P e)
  let h := HomologicalComplex.homologyFunctor (ASh Y) (.up ℤ) (n : ℤ)
  change (h.map u.hom) ≫ (h.map v.hom ≫ gI) =
    (h.map a.hom ≫ gS) ≫ (P e).map (homologyMap g (n : ℤ))
  calc
    _ = h.map (u ≫ v).hom ≫ gI := (h.map_comp_assoc _ _ _).symm
    _ = h.map (a ≫ b).hom ≫ gI := congrArg (· ≫ gI) he
    _ = h.map a.hom ≫ (h.map b.hom ≫ gI) := h.map_comp_assoc _ _ _
    _ = _ := (congrArg (h.map a.hom ≫ ·) hn).trans (Category.assoc _ _ _).symm

#print axioms supportedSingularToInjectiveCohomologyDeck_square

end

end MumfordUpstream.SupportedInjectiveCohomologyDeck

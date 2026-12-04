import MumfordUpstream.SupportedInjectiveSectionsDeck
import MumfordUpstream.RelativeOpenPullbackCast

/-! # The geometric relative Betti action on the supported injective sections -/

namespace MumfordUpstream.InvariantOpenRelativeBettiDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.RelativeOpenPullbackCast
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SupportedSingularSheafDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SupportedInjectiveSectionsDeck
open MumfordUpstream.SingularResolutionDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

variable {X : TopCat.{0}} (e : X ≅ X) (O : Opens X) (n : ℕ)
variable [T2Space X] [∀ V : Opens X, ParacompactSpace V] (hX : ContractibleNeighborhoodBasis X)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
local instance P_additive : (P e).Additive where map_add := by intros; rfl
private abbrev O' := (Opens.map e.hom).obj O
private abbrev R (V : Opens X) := relativeCohomologyPresheaf Q X (V : Set X) n
private abbrev E := (supportEvaluation X ⊤).mapHomologicalComplex (.up ℤ)
private abbrev f (V : Opens X) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX V
private abbrev C (V : Opens X) := supportedInjectiveComplex X V
private abbrev S (V : Opens X) := supportedSingularComplex X V
private abbrev H := HomologicalComplex.homologyFunctor Ab (.up ℤ) (n : ℤ)

/-- The additive isomorphism from true relative Betti cohomology on the top
open to cohomology in the supported injective resolution. -/
def relativeBettiToInjectiveSectionsIso (V : Opens X) :
    UQ.obj ((R n V).obj (op ⊤)) ≅ (E.obj (C V)).homology (n : ℤ) :=
  extendedRelativeBettiToSupportedSectionsIso X V ⊤ n ≪≫
    SingularFlasqueOn.Singular.supportedSingularInjectiveHomologyIso X hX V ⊤ (n : ℤ)

private theorem relativeBettiToInjectiveSectionsIso_cast {V W : Opens X} (h : V = W) :
    (relativeBettiToInjectiveSectionsIso n hX V).hom ≫ (H n).map (E.map (eqToHom (congrArg C h))) =
      UQ.map ((eqToHom (congrArg (R n) h)).app (op ⊤)) ≫ (relativeBettiToInjectiveSectionsIso n hX W).hom := by
  subst W
  let a := (relativeBettiToInjectiveSectionsIso n hX V).hom
  change a ≫ (H n).map (E.map (𝟙 (C V))) = UQ.map (𝟙 ((R n V).obj (op ⊤))) ≫ a
  rw [E.map_id, (H n).map_id, UQ.map_id]
  exact (Category.comp_id a).trans (Category.id_comp a).symm

private abbrev r := (relativeOpenPresheafPullback e.hom O n).app (op ⊤)

/-- The additive relative comparison intertwines the genuine geometric pullback
on the ambient pair and the chosen supported injective resolution. -/
theorem relativeBettiToInjectiveSectionsIso_pullback :
    UQ.map (r e O n) ≫ (relativeBettiToInjectiveSectionsIso n hX (O' e O)).hom =
      (relativeBettiToInjectiveSectionsIso n hX O).hom ≫
        (H n).map (E.map (supportedInjectiveDeckPullback e O).hom) := by
  let a := (extendedRelativeBettiToSupportedSectionsIso X O ⊤ n).hom
  let b := (extendedRelativeBettiToSupportedSectionsIso X (O' e O) ⊤ n).hom
  let l := (H n).map (E.map (f hX O))
  let m := (H n).map (E.map (f hX (O' e O)))
  let g := (H n).map (E.map (supportedSingularDeckPullback e O).hom)
  let k := (H n).map (E.map (supportedInjectiveDeckPullback e O).hom)
  have h₁ : UQ.map (r e O n) ≫ b = a ≫ g :=
    extendedRelativeBettiToSupportedSectionsIso_pullback e O ⊤ n
  have h₂ : l ≫ k = g ≫ m :=
    supportedSingularToInjectiveSectionsDeck_square e O hX hX (n : ℤ)
  change UQ.map (r e O n) ≫ (b ≫ m) = (a ≫ l) ≫ k
  calc
    _ = (UQ.map (r e O n) ≫ b) ≫ m := (Category.assoc _ _ _).symm
    _ = (a ≫ g) ≫ m := congrArg (· ≫ m) h₁
    _ = a ≫ (l ≫ k) := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) h₂.symm)
    _ = _ := (Category.assoc _ _ _).symm

private abbrev K (V : Opens X) : CochainComplex.Plus (ASh X) :=
  ⟨C V, ⟨0, inferInstance⟩⟩

/-- The geometric supported injective cochain pullback after holding the
specified invariant open complement fixed. -/
def invariantOpenSupportedInjectiveDeck (h : O' e O = O) :
    K O ⟶ (P e).mapCochainComplexPlus.obj (K O) :=
  supportedInjectiveDeckPullback e O ≫
    (P e).mapCochainComplexPlus.map (eqToHom (congrArg K h))

/-- In degree `n`, the global supported injective action for a fixed
complement is the actual relative singular cohomology action. -/
theorem invariantOpenRelativeBettiToInjectiveSectionsIso_square (h : O' e O = O) :
    UQ.map (r e O n ≫ (eqToHom (congrArg (R n) h)).app (op ⊤)) ≫
      (relativeBettiToInjectiveSectionsIso n hX O).hom =
    (relativeBettiToInjectiveSectionsIso n hX O).hom ≫
      (H n).map (E.map (invariantOpenSupportedInjectiveDeck e O h).hom) := by
  let a := (relativeBettiToInjectiveSectionsIso n hX O).hom
  let b := (relativeBettiToInjectiveSectionsIso n hX (O' e O)).hom
  let g := (H n).map (E.map (supportedInjectiveDeckPullback e O).hom)
  let t := (H n).map (E.map (eqToHom (congrArg C h)))
  let c := UQ.map ((eqToHom (congrArg (R n) h)).app (op ⊤))
  have h₁ : UQ.map (r e O n) ≫ b = a ≫ g :=
    relativeBettiToInjectiveSectionsIso_pullback e O n hX
  have h₂ : b ≫ t = c ≫ a := relativeBettiToInjectiveSectionsIso_cast n hX h
  have hs (V W : Opens X) (q : V = W) :
      ((P e).mapCochainComplexPlus.map (eqToHom (congrArg K q))).hom =
      ((P e).mapHomologicalComplex (.up ℤ)).map (eqToHom (congrArg C q)) := by
    subst W
    rfl
  have hg : (H n).map (E.map (invariantOpenSupportedInjectiveDeck e O h).hom) = g ≫ t := by
    change (H n).map (E.map ((supportedInjectiveDeckPullback e O).hom ≫
      ((P e).mapCochainComplexPlus.map (eqToHom (congrArg K h))).hom)) = g ≫ t
    rw [hs (O' e O) O h, E.map_comp, (H n).map_comp] <;> rfl
  change UQ.map (r e O n ≫ (eqToHom (congrArg (R n) h)).app (op ⊤)) ≫ a = _
  calc
    _ = UQ.map (r e O n) ≫ (c ≫ a) := (congrArg (· ≫ a) (UQ.map_comp _ _)).trans (Category.assoc _ _ _)
    _ = (UQ.map (r e O n) ≫ b) ≫ t := (congrArg (UQ.map (r e O n) ≫ ·) h₂.symm).trans
      (Category.assoc _ _ _).symm
    _ = a ≫ (g ≫ t) := (congrArg (· ≫ t) h₁).trans (Category.assoc _ _ _)
    _ = _ := congrArg (a ≫ ·) hg.symm

#print axioms relativeBettiToInjectiveSectionsIso_pullback
#print axioms invariantOpenRelativeBettiToInjectiveSectionsIso_square

end

end MumfordUpstream.InvariantOpenRelativeBettiDeck

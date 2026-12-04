import MumfordUpstream.SupportedSingularCohomologySheaf

/-! # Homeomorphisms of pairs act compatibly on the local relative cohomology sheaf -/

namespace MumfordUpstream.SupportedSingularSheafDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SectionCohomologyNaturality MumfordUpstream.SectionCohomologyPushforward
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SingularResolutionDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev UZ : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev R (X : TopCat.{0}) (O : Opens X) (n : ℕ) :=
  relativeCohomologyPresheaf Q X (O : Set X) n

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) (n : ℕ)

private abbrev OX := (Opens.map f).obj O

/-- Pullback of the relative Betti presheaf for the pair given by an ambient
open complement and its inverse image. -/
def relativeOpenPresheafPullback : R Y O n ⟶ (TopCat.Presheaf.pushforward C f).obj (R X (OX f O) n) where
  app U := relativeSingularCohomologyMap Q (inverseImageOpenMap f U.unop)
    (show MapsTo _ (relativeOpenSubspace (OX f O : Set X) ((Opens.map f).obj U.unop))
      (relativeOpenSubspace (O : Set Y) U.unop) from fun _ hx => hx) n
  naturality U V m := by
    let g := inverseImageOpenMap f U.unop
    let h := inverseImageOpenMap f V.unop
    let i := (Opens.toTopCat Y).map m.unop
    let j := (Opens.toTopCat X).map ((Opens.map f).map m.unop)
    let hg : MapsTo g (relativeOpenSubspace (OX f O : Set X) ((Opens.map f).obj U.unop))
      (relativeOpenSubspace (O : Set Y) U.unop) := fun _ hx => hx
    let hh : MapsTo h (relativeOpenSubspace (OX f O : Set X) ((Opens.map f).obj V.unop))
      (relativeOpenSubspace (O : Set Y) V.unop) := fun _ hx => hx
    let hi : MapsTo i (relativeOpenSubspace (O : Set Y) V.unop)
      (relativeOpenSubspace (O : Set Y) U.unop) := fun _ hx => hx
    let hj : MapsTo j (relativeOpenSubspace (OX f O : Set X) ((Opens.map f).obj V.unop))
      (relativeOpenSubspace (OX f O : Set X) ((Opens.map f).obj U.unop)) := fun _ hx => hx
    change relativeSingularCohomologyMap Q i hi n ≫ relativeSingularCohomologyMap Q h hh n =
      relativeSingularCohomologyMap Q g hg n ≫ relativeSingularCohomologyMap Q j hj n
    rw [relativeSingularCohomologyMap_comp Q h i hh hi, relativeSingularCohomologyMap_comp Q j g hj hg]
    apply relativeMap_congr
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl

/-- Pullback of the sheaf of relative singular cohomology along the
map of pairs with inverse-image open complement. -/
def relativeOpenSheafPullback : relativeOpenCohomologySheaf Y O n ⟶
    (TopCat.Sheaf.pushforward C f).obj (relativeOpenCohomologySheaf X (OX f O) n) :=
  ⟨sheafifyLift (J Y) (relativeOpenPresheafPullback f O n ≫
    (TopCat.Presheaf.pushforward C f).map (toSheafify (J X) (R X (OX f O) n)))
    ((TopCat.Sheaf.pushforward C f).obj (relativeOpenCohomologySheaf X (OX f O) n)).property⟩

/-- The sheaf pullback is normalized by the rational Betti presheaf map. -/
theorem relativeOpenSheafPullback_unit :
    toSheafify (J Y) (R Y O n) ≫ (relativeOpenSheafPullback f O n).hom =
      relativeOpenPresheafPullback f O n ≫
        (TopCat.Presheaf.pushforward C f).map (toSheafify (J X) (R X (OX f O) n)) :=
  toSheafify_sheafifyLift _ _ _

/-- Morphisms from the underlying additive sheaf of relative rational
cohomology are determined by their values on relative classes. -/
theorem rationalRelativeSheaf_hom_ext {T : Y.Sheaf Ab}
    {a b : (rationalSheafForget Y).obj (relativeOpenCohomologySheaf Y O n) ⟶ T}
    (h : ∀ U : Opens Y, UQ.map ((toSheafify (J Y) (R Y O n)).app (op U)) ≫ a.hom.app (op U) =
      UQ.map ((toSheafify (J Y) (R Y O n)).app (op U)) ≫ b.hom.app (op U)) : a = b := by
  let Z := R Y O n
  let e := (sheafComposeNatIso (J Y) UQ (sheafificationAdjunction (J Y) C)
    (sheafificationAdjunction (J Y) Ab)).app Z
  apply (cancel_epi e.hom).mp
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ T.property
  apply NatTrans.ext
  funext V
  let U := V.unop
  have he : (toSheafify (J Y) (Z ⋙ UQ)).app (op U) ≫ e.hom.hom.app (op U) =
      UQ.map ((toSheafify (J Y) Z).app (op U)) := congrArg (fun t => t.app (op U))
    (sheafComposeNatTrans_fac (J Y) UQ (sheafificationAdjunction (J Y) C)
      (sheafificationAdjunction (J Y) Ab) Z)
  change (toSheafify (J Y) (Z ⋙ UQ)).app (op U) ≫ (e.hom.hom.app (op U) ≫ a.hom.app (op U)) =
    (toSheafify (J Y) (Z ⋙ UQ)).app (op U) ≫ (e.hom.hom.app (op U) ≫ b.hom.app (op U))
  rw [← Category.assoc, ← Category.assoc, he, h U]

variable (e : X ≅ Y)

/-- The actual supported cochain pullback and exact pushforward induce the map
on supported cohomology sheaves used by the native derived model. -/
def supportedCohomologyDeck : (supportedSingularComplex Y O).homology (n : ℤ) ⟶
    (TopCat.Sheaf.pushforward Ab e.hom).obj
      ((supportedSingularComplex X (OX e.hom O)).homology (n : ℤ)) :=
  homologyMap (supportedSingularDeckPullback e O).hom (n : ℤ) ≫
    (pushforwardCohomologyIso e (supportedSingularComplex X (OX e.hom O)) (n : ℤ)).hom

/-- The normalized cohomology-sheaf comparison intertwines the geometric
pullbacks on the two actual models of relative cohomology. -/
theorem relativeBettiToSupportedCohomologySheafIso_pullback
    [T2Space X] [T2Space Y]
    (hX : ∀ U : Opens X, ParacompactSpace U) (hY : ∀ U : Opens Y, ParacompactSpace U) :
    (relativeBettiToSupportedCohomologySheafIso Y hY O n).hom ≫ supportedCohomologyDeck O n e =
      (rationalSheafForget Y).map (relativeOpenSheafPullback e.hom O n) ≫
        (TopCat.Sheaf.pushforward Ab e.hom).map
          (relativeBettiToSupportedCohomologySheafIso X hX (OX e.hom O) n).hom := by
  apply rationalRelativeSheaf_hom_ext O n
  intro U
  let V := (Opens.map e.hom).obj U
  letI : ParacompactSpace U := hY U
  letI : ParacompactSpace (U ⊓ O : Opens Y) := hY _
  letI : ParacompactSpace V := hX V
  letI : ParacompactSpace (V ⊓ OX e.hom O : Opens X) := hX _
  let K := supportedSingularComplex Y O
  let L := supportedSingularComplex X (OX e.hom O)
  let P := TopCat.Sheaf.pushforward Ab e.hom
  let M := (P.mapHomologicalComplex (.up ℤ)).obj L
  let s : K ⟶ M := (supportedSingularDeckPullback e O).hom
  let t := (pushforwardCohomologyIso e L (n : ℤ)).hom.hom.app (op U)
  let g := homologyMap (((supportEvaluation Y U).mapHomologicalComplex (.up ℤ)).map s) (n : ℤ)
  let a := UQ.map ((toSheafify (J Y) (R Y O n)).app (op U))
  let b := UQ.map ((toSheafify (J X) (R X (OX e.hom O) n)).app (op V))
  let c := (relativeBettiToSupportedCohomologySheafIso Y hY O n).hom.hom.app (op U)
  let d := (relativeBettiToSupportedCohomologySheafIso X hX (OX e.hom O) n).hom.hom.app (op V)
  let p := (extendedRelativeBettiToSupportedSectionsIso Y O U n).hom
  let q := (extendedRelativeBettiToSupportedSectionsIso X (OX e.hom O) V n).hom
  let m := UQ.map ((relativeOpenPresheafPullback e.hom O n).app (op U))
  let k := UQ.map ((relativeOpenSheafPullback e.hom O n).hom.app (op U))
  let cK := sectionCohomologyToSheafSection Y K (n : ℤ) U
  let cM := sectionCohomologyToSheafSection Y M (n : ℤ) U
  let cL := sectionCohomologyToSheafSection X L (n : ℤ) V
  have ha : a ≫ c = p ≫ cK := relativeBettiToSupportedCohomologySheafIso_unit Y hY O n U
  have hb : b ≫ d = q ≫ cL := relativeBettiToSupportedCohomologySheafIso_unit X hX (OX e.hom O) n V
  have hk : a ≫ k = m ≫ b := by
    rw [← UQ.map_comp, ← UQ.map_comp]
    exact congrArg UQ.map (congrArg (fun r => r.app (op U)) (relativeOpenSheafPullback_unit e.hom O n))
  have hg : g ≫ cM = cK ≫ (homologyMap s (n : ℤ)).hom.app (op U) :=
    sectionCohomologyToSheafSection_naturality Y s (n : ℤ) U
  have ht : cM ≫ t = cL := sectionCohomologyToSheafSection_pushforward e L (n : ℤ) U
  have hm : m ≫ q = p ≫ g := extendedRelativeBettiToSupportedSectionsIso_pullback e O U n
  change a ≫ (c ≫ (homologyMap s (n : ℤ)).hom.app (op U) ≫ t) = a ≫ (k ≫ d)
  calc
    _ = (a ≫ c) ≫ (homologyMap s (n : ℤ)).hom.app (op U) ≫ t := by
      simp only [Category.assoc]
    _ = p ≫ (cK ≫ (homologyMap s (n : ℤ)).hom.app (op U)) ≫ t := by
      rw [ha]
      simp only [Category.assoc]
    _ = (p ≫ g) ≫ (cM ≫ t) := by rw [← hg]; simp only [Category.assoc]
    _ = m ≫ (q ≫ cL) := by rw [ht, ← hm, Category.assoc]
    _ = (m ≫ b) ≫ d := by rw [← hb, Category.assoc]
    _ = _ := by rw [← hk, Category.assoc]

#print axioms relativeBettiToSupportedCohomologySheafIso_pullback

end

end MumfordUpstream.SupportedSingularSheafDeck

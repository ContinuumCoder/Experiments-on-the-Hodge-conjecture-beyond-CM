import MumfordUpstream.SupportedSingularDeckEvaluation
import MumfordUpstream.CochainExtensionComposition
import OAI.Algebra.Homology.LiftToInjective

/-! # Evaluating the geometric supported deck pullback on open sections -/

namespace MumfordUpstream.SupportedSingularDeckSections

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Set
open OAI.AlgebraicTopology.Singular OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.SingularResolutionDeck MumfordUpstream.SupportedSingularDeckEvaluation
open MumfordUpstream.SupportedSingularCoefficientComparison
open MumfordUpstream.CochainExtensionComposition
open MumfordUpstream.SupportedSingularBettiPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Z := ComplexShape.embeddingUpNat
private abbrev C (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X
private abbrev E (X : TopCat.{0}) := (C X).extend Z
local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

variable {X Y : TopCat.{0}} (e : X ≅ Y) (V W : Opens Y)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev c := SheafCochainRestriction.singularRestrictionSheafComplex ℚ e.hom
private abbrev pull (A : Opens Y) := (Opens.map e.hom).obj A
private abbrev Ev (T : TopCat.{0}) (A : Opens T) := supportEvaluation T A
private abbrev sy := sheafSectionsSupportedOutside Y V
private abbrev sx := sheafSectionsSupportedOutside X (pull e V)
private abbrev ay := (sheafSectionsSupportedOutsideInclusion Y V).mapHomologicalComplex (.up ℤ)
private abbrev ax := (sheafSectionsSupportedOutsideInclusion X (pull e V)).mapHomologicalComplex (.up ℤ)

private theorem extendedAbsolutePullback_sections :
    ((Ev Y W).mapHomologicalComplex (.up ℤ)).map (extendedGeometricSingularPullback e) ≫
        (mapExtendCanonicalIso (Ev X (pull e W)) (C X) Z).hom =
      (mapExtendCanonicalIso (Ev Y W) (C Y) Z).hom ≫ extendMap (additiveSingularSectionsPullback e.hom W) Z := by
  let F := P e
  let G := Ev Y W
  let H := Ev X (pull e W)
  let p := mapExtendCanonicalIso F (C X) Z
  let q := mapExtendCanonicalIso G (C Y) Z
  let r := mapExtendCanonicalIso G ((F.mapHomologicalComplex (.up ℕ)).obj (C X)) Z
  let g := extendMap (c e) Z
  let GZ := G.mapHomologicalComplex (.up ℤ)
  let t := extendMap (additiveSingularSectionsPullback e.hom W) Z
  have h : (mapExtendCanonicalIso H (C X) Z).hom = GZ.map p.hom ≫ r.hom := by
    exact mapExtendCanonicalIso_comp F G (C X)
  have hn : GZ.map g ≫ r.hom = q.hom ≫ t := mapExtendCanonicalIso_naturality G (C Y) Z (c e)
  change GZ.map (g ≫ p.inv) ≫ (mapExtendCanonicalIso H (C X) Z).hom = q.hom ≫ t
  rw [h, GZ.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc, hn]

private abbrev suppEval (T : TopCat.{0}) (O U : Opens T) := sheafSectionsSupportedOutside T O ⋙ Ev T U
private abbrev suppInc (T : TopCat.{0}) (O U : Opens T) := Functor.whiskerRight (sheafSectionsSupportedOutsideInclusion T O) (Ev T U)

private def evalSupportExtensionIso (T : TopCat.{0}) (O U : Opens T) :
    ((suppEval T O U).mapHomologicalComplex (.up ℤ)).obj (E T) ≅
      (((suppEval T O U).mapHomologicalComplex (.up ℕ)).obj (C T)).extend Z :=
  mapExtendCanonicalIso (suppEval T O U) (C T) Z

private theorem evalSupportExtensionIso_inclusion (T : TopCat.{0}) (O U : Opens T) :
    ((suppInc T O U).mapHomologicalComplex (.up ℤ)).app (E T) ≫
        (mapExtendCanonicalIso (Ev T U) (C T) Z).hom =
      (evalSupportExtensionIso T O U).hom ≫ extendMap (((suppInc T O U).mapHomologicalComplex (.up ℕ)).app (C T)) Z :=
  mapExtendCanonicalIso_natTrans (suppEval T O U) (C T) Z (suppInc T O U)

private theorem sectionInclusion_mono (T : TopCat.{0}) (O U : Opens T) :
    Mono (((suppInc T O U).mapHomologicalComplex (.up ℕ)).app (C T)) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  let F := Ev T U
  have : PreservesFiniteLimits F := by
    change PreservesFiniteLimits ((sheafToPresheaf (Opens.grothendieckTopology T) Ab) ⋙
      ((evaluation (Opens T)ᵒᵖ Ab).obj (Opposite.op U)))
    let G := sheafToPresheaf (Opens.grothendieckTopology T) Ab
    let : PreservesFiniteLimits G := CategoryTheory.Sheaf.instPreservesFiniteLimitsFunctorOppositeSheafToPresheafOfHasFiniteLimits
    exact comp_preservesFiniteLimits _ _
  change Mono (F.map (kernel.ι ((toOpenRestrictionPushforward T O).app ((C T).X n))))
  infer_instance

/-- Evaluation and the good integer extension carry the sheaf-level supported
deck pullback to the actual supported-section pullback on the inverse-image open. -/
theorem supportedSingularDeckPullback_sections :
    ((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom ≫
        (evalSupportExtensionIso X (pull e V) (pull e W)).hom =
      (evalSupportExtensionIso Y V W).hom ≫ extendMap (additiveSupportedSectionsPullback e.hom V W) Z := by
  let t := ((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom
  let a := (evalSupportExtensionIso Y V W).hom
  let b := (evalSupportExtensionIso X (pull e V) (pull e W)).hom
  let s := extendMap (additiveSupportedSectionsPullback e.hom V W) Z
  let j := ((suppInc X (pull e V) (pull e W)).mapHomologicalComplex (.up ℕ)).app (C X)
  let i := ((suppInc Y V W).mapHomologicalComplex (.up ℕ)).app (C Y)
  let E₀ := (Ev Y W).mapHomologicalComplex (.up ℤ)
  let j' := ((suppInc X (pull e V) (pull e W)).mapHomologicalComplex (.up ℤ)).app (E X)
  let i' := ((suppInc Y V W).mapHomologicalComplex (.up ℤ)).app (E Y)
  let p := (mapExtendCanonicalIso (Ev X (pull e W)) (C X) Z).hom
  let q := (mapExtendCanonicalIso (Ev Y W) (C Y) Z).hom
  let g := extendedGeometricSingularPullback e
  let u := extendMap (additiveSingularSectionsPullback e.hom W) Z
  let : Mono j := sectionInclusion_mono X (pull e V) (pull e W)
  let : Mono (extendMap j Z) := OAI.Algebra.Homology.LiftToInjective.CochainComplex.mono_extendMap_nat j
  have h : t ≫ j' = i' ≫ E₀.map g := by
    let d := ((P e).mapHomologicalComplex (.up ℤ)).map ((ax e V).app (E X))
    change E₀.map (supportedSingularDeckPullback e V).hom ≫ E₀.map d = E₀.map ((ay V).app (E Y)) ≫ E₀.map g
    rw [← E₀.map_comp, ← E₀.map_comp]
    exact congrArg E₀.map (supportedSingularDeckPullback_inclusion e V)
  have h₁ : j' ≫ p = b ≫ extendMap j Z := evalSupportExtensionIso_inclusion X (pull e V) (pull e W)
  have h₂ : i' ≫ q = a ≫ extendMap i Z := evalSupportExtensionIso_inclusion Y V W
  have h₃ : E₀.map g ≫ p = q ≫ u := extendedAbsolutePullback_sections e W
  have h₄ : s ≫ extendMap j Z = extendMap i Z ≫ u := by
    let F := Z.extendFunctor Ab
    change F.map (additiveSupportedSectionsPullback e.hom V W) ≫ F.map j =
      F.map i ≫ F.map (additiveSingularSectionsPullback e.hom W)
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (additiveSupportedSectionsPullback_inclusion e.hom V W)
  change t ≫ b = a ≫ s
  apply (cancel_mono (extendMap j Z)).1
  calc
    _ = t ≫ (b ≫ extendMap j Z) := Category.assoc _ _ _
    _ = t ≫ (j' ≫ p) := congrArg (t ≫ ·) h₁.symm
    _ = (t ≫ j') ≫ p := (Category.assoc _ _ _).symm
    _ = (i' ≫ E₀.map g) ≫ p := congrArg (· ≫ p) h
    _ = i' ≫ (q ≫ u) := (Category.assoc _ _ _).trans (congrArg (i' ≫ ·) h₃)
    _ = (a ≫ extendMap i Z) ≫ u := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) h₂)
    _ = a ≫ (s ≫ extendMap j Z) := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) h₄.symm)
    _ = _ := (Category.assoc _ _ _).symm

/-- The supported-section cohomology comparison from the integer complex to
the original nonnegative singular cochain complex. -/
def supportedSectionExtensionHomologyIso (T : TopCat.{0}) (O U : Opens T) (n : ℕ) :
    (((suppEval T O U).mapHomologicalComplex (.up ℤ)).obj (E T)).homology (n : ℤ) ≅
      (((suppEval T O U).mapHomologicalComplex (.up ℕ)).obj (C T)).homology n :=
  homologyMapIso (evalSupportExtensionIso T O U) (n : ℤ) ≪≫
    ((((suppEval T O U).mapHomologicalComplex (.up ℕ)).obj (C T)).extendHomologyIso Z (j := n) rfl)

private theorem supportedSectionExtensionHomologyIso_pullback (n : ℕ) :
    homologyMap (((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom) (n : ℤ) ≫
        (supportedSectionExtensionHomologyIso X (pull e V) (pull e W) n).hom =
      (supportedSectionExtensionHomologyIso Y V W n).hom ≫ homologyMap (additiveSupportedSectionsPullback e.hom V W) n := by
  let g := additiveSupportedSectionsPullback e.hom V W
  let s := ((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom
  let a := (evalSupportExtensionIso Y V W).hom
  let b := (evalSupportExtensionIso X (pull e V) (pull e W)).hom
  let A := ((suppEval Y V W).mapHomologicalComplex (.up ℕ)).obj (C Y)
  let B := ((suppEval X (pull e V) (pull e W)).mapHomologicalComplex (.up ℕ)).obj (C X)
  let u := (A.extendHomologyIso Z (j := n) rfl).hom
  let v := (B.extendHomologyIso Z (j := n) rfl).hom
  let H := HomologicalComplex.homologyFunctor Ab (.up ℤ) (n : ℤ)
  have h : H.map s ≫ H.map b = H.map a ≫ H.map (extendMap g Z) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (supportedSingularDeckPullback_sections e V W)
  have h' : H.map (extendMap g Z) ≫ v = u ≫ homologyMap g n :=
    extendHomologyIso_hom_naturality (e := Z) (φ := g) (hj' := rfl)
  change H.map s ≫ (H.map b ≫ v) = (H.map a ≫ u) ≫ homologyMap g n
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev rel (T : TopCat.{0}) (O U : Opens T) (n : ℕ) :=
    relativeSingularCohomology Q (TopCat.of U) (relativeOpenSubspace (O : Set T) U) n

/-- Actual relative Betti cohomology computes the integer-indexed additive
supported singular-cochain model used for purity. -/
def extendedRelativeBettiToSupportedSectionsIso (T : TopCat.{0}) (O U : Opens T)
    [ParacompactSpace U] [T2Space U] [ParacompactSpace (U ⊓ O : Opens T)] [T2Space (U ⊓ O : Opens T)]
    (n : ℕ) : UQ.obj (rel T O U n) ≅ (((suppEval T O U).mapHomologicalComplex (.up ℤ)).obj (E T)).homology (n : ℤ) :=
  relativeBettiToSupportedSectionsIso T O U n ≪≫ (supportedSectionExtensionHomologyIso T O U n).symm

private abbrev evalSupportRestrict (T : TopCat.{0}) (O : Opens T) {U W : Opens T} (i : U ⟶ W) :=
  SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction T (.up ℤ)
    (((sheafSectionsSupportedOutside T O).mapHomologicalComplex (.up ℤ)).obj (E T)) i

private theorem supportedSectionExtensionHomologyIso_restrict (T : TopCat.{0}) (O : Opens T) {U W : Opens T}
    (i : U ⟶ W) (n : ℕ) :
    homologyMap (evalSupportRestrict T O i) (n : ℤ) ≫ (supportedSectionExtensionHomologyIso T O U n).hom =
      (supportedSectionExtensionHomologyIso T O W n).hom ≫ homologyMap (additiveSupportedSectionsRestriction T O i) n := by
  let a := (evalSupportExtensionIso T O W).hom
  let b := (evalSupportExtensionIso T O U).hom
  let g := additiveSupportedSectionsRestriction T O i
  let s := evalSupportRestrict T O i
  let A := ((suppEval T O W).mapHomologicalComplex (.up ℕ)).obj (C T)
  let B := ((suppEval T O U).mapHomologicalComplex (.up ℕ)).obj (C T)
  let u := (A.extendHomologyIso Z (j := n) rfl).hom
  let v := (B.extendHomologyIso Z (j := n) rfl).hom
  let H := HomologicalComplex.homologyFunctor Ab (.up ℤ) (n : ℤ)
  let k := Functor.whiskerLeft (sheafSectionsSupportedOutside T O)
    (SectionRestrictionCone.TopCat.Sheaf.supportEvaluationRestriction T i)
  have hs : s ≫ b = a ≫ extendMap g Z := mapExtendCanonicalIso_natTrans (suppEval T O W) (C T) Z k
  have h : H.map s ≫ H.map b = H.map a ≫ H.map (extendMap g Z) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map hs
  have h' : H.map (extendMap g Z) ≫ v = u ≫ homologyMap g n :=
    extendHomologyIso_hom_naturality (e := Z) (φ := g) (hj' := rfl)
  change H.map s ≫ (H.map b ≫ v) = (H.map a ≫ u) ≫ homologyMap g n
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- The integer-indexed comparison commutes with restriction of neighborhoods. -/
theorem extendedRelativeBettiToSupportedSectionsIso_restrict (T : TopCat.{0}) (O : Opens T) {U W : Opens T} (i : U ⟶ W)
    [ParacompactSpace W] [T2Space W] [ParacompactSpace (W ⊓ O : Opens T)] [T2Space (W ⊓ O : Opens T)]
    [ParacompactSpace U] [T2Space U] [ParacompactSpace (U ⊓ O : Opens T)] [T2Space (U ⊓ O : Opens T)]
    (n : ℕ) :
    UQ.map (homologyMap ((relativeCochainPresheaf Q T (O : Set T)).map i.op) n) ≫
        (extendedRelativeBettiToSupportedSectionsIso T O U n).hom =
      (extendedRelativeBettiToSupportedSectionsIso T O W n).hom ≫ homologyMap (evalSupportRestrict T O i) (n : ℤ) := by
  let c := supportedSectionExtensionHomologyIso T O U n
  let d := supportedSectionExtensionHomologyIso T O W n
  let a := relativeBettiToSupportedSectionsIso T O U n
  let b := relativeBettiToSupportedSectionsIso T O W n
  let s := homologyMap (evalSupportRestrict T O i) (n : ℤ)
  let t := homologyMap (additiveSupportedSectionsRestriction T O i) n
  have hs : s ≫ c.hom = d.hom ≫ t := supportedSectionExtensionHomologyIso_restrict T O i n
  apply (cancel_mono c.hom).1
  have ht := relativeBettiToSupportedSectionsIso_restrict T O i n
  change (_ ≫ a.hom ≫ c.inv) ≫ c.hom = ((b.hom ≫ d.inv) ≫ s) ≫ c.hom
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hs]
  exact ht

/-- The relative Betti comparison for the supported singular model intertwines
the actual homeomorphism actions in integer degree, including all extension maps. -/
theorem extendedRelativeBettiToSupportedSectionsIso_pullback
    [ParacompactSpace W] [T2Space W] [ParacompactSpace (W ⊓ V : Opens Y)] [T2Space (W ⊓ V : Opens Y)]
    [ParacompactSpace (pull e W)] [T2Space (pull e W)]
    [ParacompactSpace (pull e W ⊓ pull e V : Opens X)] [T2Space (pull e W ⊓ pull e V : Opens X)]
    (n : ℕ) :
    UQ.map (relativeSingularCohomologyMap Q (inverseImageOpenMap e.hom W)
      (show MapsTo _ (relativeOpenSubspace (pull e V : Set X) (pull e W)) (relativeOpenSubspace (V : Set Y) W)
        from fun _ hx => hx) n) ≫
      (extendedRelativeBettiToSupportedSectionsIso X (pull e V) (pull e W) n).hom =
    (extendedRelativeBettiToSupportedSectionsIso Y V W n).hom ≫
      homologyMap (((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom) (n : ℤ) := by
  let c := supportedSectionExtensionHomologyIso X (pull e V) (pull e W) n
  let d := supportedSectionExtensionHomologyIso Y V W n
  let a := relativeBettiToSupportedSectionsIso X (pull e V) (pull e W) n
  let b := relativeBettiToSupportedSectionsIso Y V W n
  let s := homologyMap (((Ev Y W).mapHomologicalComplex (.up ℤ)).map (supportedSingularDeckPullback e V).hom) (n : ℤ)
  let t := homologyMap (additiveSupportedSectionsPullback e.hom V W) n
  have hs : s ≫ c.hom = d.hom ≫ t := supportedSectionExtensionHomologyIso_pullback e V W n
  apply (cancel_mono c.hom).1
  have ht := relativeBettiToSupportedSectionsIso_pullback e.hom V W n
  change (_ ≫ a.hom ≫ c.inv) ≫ c.hom = ((b.hom ≫ d.inv) ≫ s) ≫ c.hom
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hs]
  exact ht

#print axioms supportedSingularDeckPullback_sections
#print axioms extendedRelativeBettiToSupportedSectionsIso_pullback
#print axioms extendedRelativeBettiToSupportedSectionsIso_restrict

end

end MumfordUpstream.SupportedSingularDeckSections

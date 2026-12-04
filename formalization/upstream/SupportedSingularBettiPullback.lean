import MumfordUpstream.SupportedSingularCoefficientComparison
import OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeComparison

/-! # Relative Betti cohomology and the geometric additive support model -/

namespace MumfordUpstream.SupportedSingularBettiPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set HomologicalComplex
open MumfordUpstream.SupportedSingularCoefficientComparison
open MumfordUpstream.SupportedSingularSectionsPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Singular OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev F := UQ.mapHomologicalComplex (.up ℕ)
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex (.up ℕ)
private abbrev S (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutside X O).mapHomologicalComplex (.up ℕ)).obj
    (SheafCochain.singularCochainSheafComplex ℚ X)

private abbrev relativePair (X : TopCat.{0}) (O W : Opens X) :=
  relativeSingularCochains Q (TopCat.of W) (relativeOpenSubspace (O : Set X) W)

private abbrev comparison (X : TopCat.{0}) (O W : Opens X) :=
  F.map (SupportedRelativeMap.relativeToSupportedSheafSections Q X O W) ≫
    (supportedSingularSectionCochainForgetIso X O W).hom

/-- The canonical relative singular comparison computes the actual additive
supported-section cohomology with all coefficients still tracked. -/
def relativeBettiToSupportedSectionsIso (X : TopCat.{0}) (O W : Opens X)
    [ParacompactSpace W] [T2Space W] [ParacompactSpace (W ⊓ O : Opens X)] [T2Space (W ⊓ O : Opens X)]
    (n : ℕ) : UQ.obj ((relativePair X O W).homology n) ≅ ((E X W).obj (S X O)).homology n := by
  let r := SupportedRelativeMap.relativeToSupportedSheafSections Q X O W
  let : QuasiIso r := SupportedRelativeComparison.quasiIso_relativeToSupportedSheafSections_of_paracompact ℚ X O W
  let : QuasiIso (comparison X O W) := by
    change QuasiIso (F.map r ≫ (supportedSingularSectionCochainForgetIso X O W).hom)
    infer_instance
  exact (((relativePair X O W).sc n).mapHomologyIso UQ).symm ≪≫
    asIso (homologyMap (comparison X O W) n)

private abbrev pullOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) := (Opens.map f).obj W
private abbrev relPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :=
  relativeSingularCochainsMap Q (inverseImageOpenMap f W)
    (show MapsTo _ (relativeOpenSubspace (pullOpen f O : Set X) (pullOpen f W))
      (relativeOpenSubspace (O : Set Y) W) from fun _ hx => hx)

private theorem comparison_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :
    F.map (relPullback f O W) ≫ comparison X (pullOpen f O) (pullOpen f W) =
      comparison Y O W ≫ additiveSupportedSectionsPullback f O W := by
  let a := SupportedRelativeMap.relativeToSupportedSheafSections Q Y O W
  let b := SupportedRelativeMap.relativeToSupportedSheafSections Q X (pullOpen f O) (pullOpen f W)
  let g := supportedSectionsPullback Q f O W
  let m := (supportedSingularSectionCochainForgetIso X (pullOpen f O) (pullOpen f W)).hom
  let p := (supportedSingularSectionCochainForgetIso Y O W).hom
  let q := additiveSupportedSectionsPullback f O W
  let d := relPullback f O W
  have h : a ≫ g = d ≫ b := relativeToSupported_pullback_square Q f O W
  have h' : F.map g ≫ m = p ≫ q := supportedSingularSectionCochainForgetIso_pullback f O W
  change F.map d ≫ (F.map b ≫ m) = (F.map a ≫ p) ≫ q
  rw [← F.map_comp_assoc, ← h, F.map_comp_assoc, h', Category.assoc]

/-- The Betti comparison intertwines pullbacks on actual relative and supported
cohomology. The inverse image of the complement is used in the source space. -/
theorem relativeBettiToSupportedSectionsIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y)
    [ParacompactSpace W] [T2Space W] [ParacompactSpace (W ⊓ O : Opens Y)] [T2Space (W ⊓ O : Opens Y)]
    [ParacompactSpace (pullOpen f W)] [T2Space (pullOpen f W)]
    [ParacompactSpace (pullOpen f W ⊓ pullOpen f O : Opens X)] [T2Space (pullOpen f W ⊓ pullOpen f O : Opens X)]
    (n : ℕ) :
    UQ.map (homologyMap (relPullback f O W) n) ≫
        (relativeBettiToSupportedSectionsIso X (pullOpen f O) (pullOpen f W) n).hom =
      (relativeBettiToSupportedSectionsIso Y O W n).hom ≫ homologyMap (additiveSupportedSectionsPullback f O W) n := by
  let d := relPullback f O W
  let A := relativePair Y O W
  let B := relativePair X (pullOpen f O) (pullOpen f W)
  let a := comparison Y O W
  let b := comparison X (pullOpen f O) (pullOpen f W)
  let g := additiveSupportedSectionsPullback f O W
  let t := (A.sc n).mapHomologyIso UQ
  let u := (B.sc n).mapHomologyIso UQ
  have h : UQ.map (homologyMap d n) ≫ u.inv = t.inv ≫ homologyMap (F.map d) n :=
    ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor C (.up ℕ) n).map d) UQ
  have h' : homologyMap (F.map d) n ≫ homologyMap b n = homologyMap a n ≫ homologyMap g n := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun m => homologyMap m n) (comparison_naturality f O W)
  change UQ.map (homologyMap d n) ≫ (u.inv ≫ homologyMap b n) = (t.inv ≫ homologyMap a n) ≫ homologyMap g n
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- The same comparison commutes with restriction of ambient neighborhoods. -/
theorem relativeBettiToSupportedSectionsIso_restrict (X : TopCat.{0}) (O : Opens X) {U W : Opens X} (i : U ⟶ W)
    [ParacompactSpace W] [T2Space W] [ParacompactSpace (W ⊓ O : Opens X)] [T2Space (W ⊓ O : Opens X)]
    [ParacompactSpace U] [T2Space U] [ParacompactSpace (U ⊓ O : Opens X)] [T2Space (U ⊓ O : Opens X)]
    (n : ℕ) :
    UQ.map (homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map i.op) n) ≫
        (relativeBettiToSupportedSectionsIso X O U n).hom =
      (relativeBettiToSupportedSectionsIso X O W n).hom ≫ homologyMap (additiveSupportedSectionsRestriction X O i) n := by
  let d := (relativeCochainPresheaf Q X (O : Set X)).map i.op
  let A := relativePair X O W
  let B := relativePair X O U
  let g := additiveSupportedSectionsRestriction X O i
  let h := OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology.supportedSingularSheafSectionsRestriction Q X O i
  let a := comparison X O W
  let b := comparison X O U
  let r := SupportedRelativeMap.relativeToSupportedSheafSections Q X O W
  let s := SupportedRelativeMap.relativeToSupportedSheafSections Q X O U
  let r' := (supportedSingularSectionCochainForgetIso X O W).hom
  let s' := (supportedSingularSectionCochainForgetIso X O U).hom
  have h₀ : d ≫ s = r ≫ h := RelativeSupportedNaturality.relativeToSupportedSheafSections_naturality Q X O i
  have h₁ : F.map h ≫ s' = r' ≫ g := supportedSingularSectionCochainForgetIso_restrict X O i
  have hc : F.map d ≫ b = a ≫ g := by
    change F.map d ≫ (F.map s ≫ s') = (F.map r ≫ r') ≫ g
    rw [← F.map_comp_assoc, h₀, F.map_comp_assoc, h₁, Category.assoc]
  let t := (A.sc n).mapHomologyIso UQ
  let u := (B.sc n).mapHomologyIso UQ
  have hd : UQ.map (homologyMap d n) ≫ u.inv = t.inv ≫ homologyMap (F.map d) n :=
    ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor C (.up ℕ) n).map d) UQ
  have he : homologyMap (F.map d) n ≫ homologyMap b n = homologyMap a n ≫ homologyMap g n := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun m => homologyMap m n) hc
  change UQ.map (homologyMap d n) ≫ (u.inv ≫ homologyMap b n) = (t.inv ≫ homologyMap a n) ≫ homologyMap g n
  rw [← Category.assoc, hd, Category.assoc, he, Category.assoc]

#print axioms relativeBettiToSupportedSectionsIso_pullback
#print axioms relativeBettiToSupportedSectionsIso_restrict

end

end MumfordUpstream.SupportedSingularBettiPullback

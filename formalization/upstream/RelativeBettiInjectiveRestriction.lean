import MumfordUpstream.InvariantOpenRelativeBettiDeck
import MumfordUpstream.SupportedRestriction

/-! Relative Betti restriction commutes with the comparison to the same
ambient supported injective resolution on every open. -/

namespace MumfordUpstream.RelativeBettiInjectiveRestriction

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf
open MumfordUpstream.InvariantOpenRelativeBettiDeck
open MumfordUpstream.SupportedSingularCohomologySheaf
open MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.SupportedRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _

variable {X : TopCat.{0}} [T2Space X] [∀ V : Opens X, ParacompactSpace V]
  (hX : ContractibleNeighborhoodBasis X) (O : Opens X)

private abbrev ev (V : Opens X) := (supportEvaluation X V).mapHomologicalComplex (.up ℤ)
private abbrev comparison := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX O

/-- Actual relative cohomology of the local ambient pair computed in
sections of the fixed supported injective resolution on the ambient space. -/
def relativeBettiToInjectiveSectionsIsoOn (V : Opens X) (n : ℕ) :
    UQ.obj ((relativeCohomologyPresheaf Q X (O : Set X) n).obj (op V)) ≅
      ((ev V).obj (supportedInjectiveComplex X O)).homology (n : ℤ) :=
  extendedRelativeBettiToSupportedSectionsIso X O V n ≪≫
    SingularFlasqueOn.Singular.supportedSingularInjectiveHomologyIso X hX O V (n : ℤ)

private abbrev injectiveRestriction {U V : Opens X} (i : U ⟶ V) :=
  ((SectionRestrictionCone.TopCat.Sheaf.supportEvaluationRestriction X i).mapHomologicalComplex
    (.up ℤ)).app (supportedInjectiveComplex X O)

/-- The genuine cochain restriction of a pair agrees with restriction on
the same supported injective resolution, including the normalized Betti
comparison at the top open. -/
theorem relativeBettiToInjectiveSectionsIsoOn_restrict {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    UQ.map (homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map i.op) n) ≫
      (relativeBettiToInjectiveSectionsIsoOn hX O U n).hom =
    (relativeBettiToInjectiveSectionsIsoOn hX O V n).hom ≫
      homologyMap (injectiveRestriction O i) (n : ℤ) := by
  let r := (SectionRestrictionCone.TopCat.Sheaf.supportEvaluationRestriction X i).mapHomologicalComplex (.up ℤ)
  let a := (extendedRelativeBettiToSupportedSectionsIso X O V n).hom
  let b := (extendedRelativeBettiToSupportedSectionsIso X O U n).hom
  let f := comparison hX O
  let p := homologyMap ((ev V).map f) (n : ℤ)
  let q := homologyMap ((ev U).map f) (n : ℤ)
  let s := homologyMap (r.app (supportedSingularComplex X O)) (n : ℤ)
  let t := homologyMap (r.app (supportedInjectiveComplex X O)) (n : ℤ)
  let g := UQ.map (homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map i.op) n)
  have hg : g ≫ b = a ≫ s := extendedRelativeBettiToSupportedSectionsIso_restrict X O i n
  have hr : p ≫ t = s ≫ q := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun m => homologyMap m (n : ℤ)) (r.naturality f)
  change g ≫ (b ≫ q) = (a ≫ p) ≫ t
  rw [← Category.assoc, hg, Category.assoc, ← hr, ← Category.assoc]

theorem relativeBettiToInjectiveSectionsIsoOn_top (n : ℕ) :
    relativeBettiToInjectiveSectionsIsoOn hX O ⊤ n = relativeBettiToInjectiveSectionsIso n hX O :=
  rfl

private abbrev SG (K : CochainComplex (X.Sheaf Ab) ℤ) :=
  ((sheafSectionsSupportedOutside X O).mapHomologicalComplex (.up ℤ)).obj K

/-- Evaluating the nested-support model on the whole ambient space gives
the sections of the original supported complex over the larger open. -/
def nestedSupportSectionsIso {V : Opens X} (h : O ≤ V) (K : CochainComplex (X.Sheaf Ab) ℤ) :
    (ev (⊤ : Opens X)).obj (nestedSupportRestrictionComplexShortComplex X h K).X₃ ≅
      (ev (⊤ ⊓ V)).obj (SG O K) :=
  (ev (⊤ : Opens X)).mapIso ((NatIso.mapHomologicalComplex (supportRestrictionToNestedNatIso X h)
    (.up ℤ)).app K).symm ≪≫ supportRestrictionSectionsIntersectionIso X V ⊤ (SG O K)

/-- The nested-support arrow is ordinary restriction on the original
supported cochain model. -/
theorem nestedSupportSectionsIso_restrict {V : Opens X} (h : O ≤ V) (K : CochainComplex (X.Sheaf Ab) ℤ) :
    (ev (⊤ : Opens X)).map (nestedSupportRestrictionComplexShortComplex X h K).g ≫
      (nestedSupportSectionsIso O h K).hom =
        sectionComplexRestriction X (.up ℤ) (SG O K) (Opens.infLELeft ⊤ V) := by
  let E := ev (⊤ : Opens X)
  let B := (NatIso.mapHomologicalComplex (supportRestrictionToNestedNatIso X h) (.up ℤ)).app K
  let s : SG O K ⟶ ((openRestrictionPushforward X V).mapHomologicalComplex (.up ℤ)).obj (SG O K) :=
    (supportRestrictionComplexShortComplex X V (SG O K)).g
  let N : SG O K ⟶ ((sheafSectionsBetweenOpens X h).mapHomologicalComplex (.up ℤ)).obj K :=
    (nestedSupportRestrictionComplexShortComplex X h K).g
  have hs : s ≫ B.hom = N := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact supportRestrictionToNestedIso_square X h (K.X n)
  have hN : N ≫ B.inv = s := by
    calc
      _ = (s ≫ B.hom) ≫ B.inv := congrArg (· ≫ B.inv) hs.symm
      _ = s ≫ (B.hom ≫ B.inv) := Category.assoc _ _ _
      _ = s ≫ 𝟙 _ := congrArg (s ≫ ·) B.hom_inv_id
      _ = s := Category.comp_id _
  change E.map N ≫ E.map B.inv ≫ (supportRestrictionSectionsIntersectionIso X V ⊤ (SG O K)).hom = _
  rw [← E.map_comp_assoc, hN]
  exact supportRestrictionSectionsIntersectionIso_restriction X V ⊤ (SG O K)

/-- Actual relative Betti restriction agrees with the nested-support arrow
in the same fixed injective resolution that defines the ambient comparison. -/
theorem relativeBettiToInjectiveSectionsIso_nested {V : Opens X} (h : O ≤ V) (n : ℕ) :
    UQ.map (homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map
      (Opens.infLELeft ⊤ V).op) n) ≫ (relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n).hom =
    (relativeBettiToInjectiveSectionsIso n hX O).hom ≫
      homologyMap ((ev (⊤ : Opens X)).map (nestedSupportRestrictionComplexShortComplex X h
        (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)).g) (n : ℤ) ≫
      (homologyMapIso (nestedSupportSectionsIso O h
        (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)) (n : ℤ)).hom := by
  rw [← relativeBettiToInjectiveSectionsIsoOn_top hX O n,
    relativeBettiToInjectiveSectionsIsoOn_restrict hX O (Opens.infLELeft ⊤ V) n]
  simp only [homologyMapIso, ← homologyMap_comp]
  congr 1
  exact congrArg (fun f => homologyMap f (n : ℤ)) (nestedSupportSectionsIso_restrict O h
    (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)).symm

#print axioms relativeBettiToInjectiveSectionsIsoOn_restrict
#print axioms relativeBettiToInjectiveSectionsIsoOn_top
#print axioms relativeBettiToInjectiveSectionsIso_nested

end
end MumfordUpstream.RelativeBettiInjectiveRestriction

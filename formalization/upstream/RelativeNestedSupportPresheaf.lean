import MumfordUpstream.RelativeCochainsOnOpen
import MumfordUpstream.SupportedRestriction

/-! The nested supported section complex is obtained by evaluating the
original supported complex on the corresponding intersections. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.SupportedRestriction MumfordUpstream.DerivedCochainSheafificationReadout
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev c := ComplexShape.up ℤ
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex c

variable (X : TopCat.{0}) (V : Opens X)

private abbrev D := openRestrictionPushforward X V
local instance : (D X V).Additive := ⟨by intros; rfl⟩

private def intersectionSectionsIso (K : CochainComplex (X.Sheaf Ab) ℤ) (W : Opens X) :
    (E X W).obj (((D X V).mapHomologicalComplex c).obj K) ≅ (E X (W ⊓ V)).obj K :=
  supportRestrictionSectionsIntersectionIso X V W K

private theorem intersectionSectionsIso_naturality (K : CochainComplex (X.Sheaf Ab) ℤ)
    {W U : Opens X} (j : U ⟶ W) :
    sectionComplexRestriction X c (((D X V).mapHomologicalComplex c).obj K) j ≫ (intersectionSectionsIso X V K U).hom =
      (intersectionSectionsIso X V K W).hom ≫ sectionComplexRestriction X c K ((intersectionOpenFunctor V).map j) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let F := (K.X n).presheaf
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp,← F.map_comp]
  congr 1

/-- The supported-section intersection comparison is natural on the
whole site of ambient opens. -/
def restrictionSectionPresheafIso (K : CochainComplex (X.Sheaf Ab) ℤ) :
    sectionComplexPresheaf (((D X V).mapHomologicalComplex c).obj K) ≅
      (intersectionOpenFunctor V).op ⋙ sectionComplexPresheaf K :=
  NatIso.ofComponents (fun W => intersectionSectionsIso X V K W.unop) (by
    intro W U j
    exact intersectionSectionsIso_naturality X V K j.unop)

variable (O : Opens X) (h : O ≤ V)

private abbrev S := sheafSectionsSupportedOutside X O
private abbrev N := sheafSectionsBetweenOpens X h
private abbrev SK (K : CochainComplex (X.Sheaf Ab) ℤ) := ((S X O).mapHomologicalComplex c).obj K

/-- Evaluating nested-support cochains agrees with ordinary supported
sections over the intersection, on every ambient open. -/
def nestedSupportSectionPresheafIso (K : CochainComplex (X.Sheaf Ab) ℤ) :
    sectionComplexPresheaf (((N X V O h).mapHomologicalComplex c).obj K) ≅
      (intersectionOpenFunctor V).op ⋙ sectionComplexPresheaf (SK X O K) := by
  let e := (NatIso.mapHomologicalComplex (supportRestrictionToNestedNatIso X h) c).app K
  let t : sectionComplexPresheaf (((N X V O h).mapHomologicalComplex c).obj K) ≅
      sectionComplexPresheaf (((D X V).mapHomologicalComplex c).obj (SK X O K)) :=
    NatIso.ofComponents (fun W => (E X W.unop).mapIso e.symm) (by
      intro W U j
      exact (sectionComplexPresheafMap e.inv).naturality j)
  exact t ≪≫ restrictionSectionPresheafIso X V (SK X O K)

#print axioms nestedSupportSectionPresheafIso

end
end MumfordUpstream.RelativeSheafRationalComplex

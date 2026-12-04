import MumfordUpstream.SupportedSingularDeckSections
import MumfordUpstream.SectionCohomologyPushforward
import Mumford.RationalCoefficientSheaves

/-! # The supported singular model computes the genuine relative cohomology sheaf -/

namespace MumfordUpstream.SupportedSingularCohomologySheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex Set
open OAI.AlgebraicTopology.Singular OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.SupportedSingularDeckSections
open MumfordUpstream.SectionCohomologyPushforward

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

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

/-- The additive supported sheaf complex from the sheafified rational singular
cochains, extended to integer indices. -/
abbrev supportedSingularComplex (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutside X O).mapHomologicalComplex (.up ℤ)).obj
    ((SheafCochain.singularCochainSheafComplex ℚ X).extend ComplexShape.embeddingUpNat)

private abbrev R (X : TopCat.{0}) (O : Opens X) (n : ℕ) :=
  relativeCohomologyPresheaf Q X (O : Set X) n

/-- The sheafification of relative Betti cohomology for the pairs
`(U, U ∩ O)` on the ambient space. -/
abbrev relativeOpenCohomologySheaf (X : TopCat.{0}) (O : Opens X) (n : ℕ) :=
  (presheafToSheaf (J X) C).obj (R X O n)

variable (X : TopCat.{0}) [T2Space X] (hX : ∀ U : Opens X, ParacompactSpace U)
  (O : Opens X) (n : ℕ)

private def sectionIso (U : Opens X) :
    (R X O n ⋙ UQ).obj (op U) ≅ (sectionCohomologyPresheaf X (supportedSingularComplex X O) n).obj (op U) := by
  letI := hX U
  letI := hX (U ⊓ O)
  exact extendedRelativeBettiToSupportedSectionsIso X O U n ≪≫
    sectionCohomologyPresheafOnOpenIso X (supportedSingularComplex X O) n U

/-- Relative Betti cohomology agrees as a presheaf with the cohomology of sections
of the additive supported singular complex. -/
def relativeBettiToSupportedSectionsPresheafIso : (R X O n ⋙ UQ) ≅
    sectionCohomologyPresheaf X (supportedSingularComplex X O) n :=
  NatIso.ofComponents (fun U => sectionIso X hX O n U.unop) (by
    intro V U i
    letI := hX U.unop
    letI := hX V.unop
    letI := hX (U.unop ⊓ O)
    letI := hX (V.unop ⊓ O)
    let a := (extendedRelativeBettiToSupportedSectionsIso X O U.unop n).hom
    let b := (extendedRelativeBettiToSupportedSectionsIso X O V.unop n).hom
    let c := (sectionCohomologyPresheafOnOpenIso X (supportedSingularComplex X O) n U.unop).hom
    let d := (sectionCohomologyPresheafOnOpenIso X (supportedSingularComplex X O) n V.unop).hom
    let r := (R X O n ⋙ UQ).map i
    let s := (sectionCohomologyPresheaf X (supportedSingularComplex X O) n).map i
    let t := homologyMap (SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X (.up ℤ)
      (supportedSingularComplex X O) i.unop) (n : ℤ)
    have h₁ : r ≫ a = b ≫ t := extendedRelativeBettiToSupportedSectionsIso_restrict X O i.unop n
    have h₂ : t ≫ c = d ≫ s := sectionCohomologyPresheafOnOpenIso_restriction X
      (supportedSingularComplex X O) n i.unop
    change r ≫ (a ≫ c) = (b ≫ d) ≫ s
    rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc])

private abbrev E := (sheafComposeNatIso (J X) UQ (sheafificationAdjunction (J X) C)
  (sheafificationAdjunction (J X) Ab)).app (R X O n)

/-- The cohomology sheaf of the supported singular cochain complex is
the actual relative rational cohomology sheaf after forgetting scalars. -/
def relativeBettiToSupportedCohomologySheafIso :
    (rationalSheafForget X).obj (relativeOpenCohomologySheaf X O n) ≅
      (supportedSingularComplex X O).homology (n : ℤ) :=
  (E X O n).symm ≪≫ (presheafToSheaf (J X) Ab).mapIso (relativeBettiToSupportedSectionsPresheafIso X hX O n) ≪≫
    sectionCohomologyPresheafSheafificationIso X (supportedSingularComplex X O) n

/-- The sheaf isomorphism carries a relative Betti class to the same local
cohomology class of the supported section complex. -/
theorem relativeBettiToSupportedCohomologySheafIso_unit (U : Opens X) :
    letI := hX U
    letI := hX (U ⊓ O)
    UQ.map ((toSheafify (J X) (R X O n)).app (op U)) ≫
        (relativeBettiToSupportedCohomologySheafIso X hX O n).hom.hom.app (op U) =
      (extendedRelativeBettiToSupportedSectionsIso X O U n).hom ≫
        sectionCohomologyToSheafSection X (supportedSingularComplex X O) n U := by
  letI := hX U
  letI := hX (U ⊓ O)
  let P := R X O n
  let e := E X O n
  let K := supportedSingularComplex X O
  let B := sectionCohomologyPresheaf X K n
  let j := (relativeBettiToSupportedSectionsPresheafIso X hX O n).hom
  let w := (sectionCohomologyPresheafSheafificationIso X K n).hom.hom.app (op U)
  let a := UQ.map ((toSheafify (J X) P).app (op U))
  let b := (toSheafify (J X) (P ⋙ UQ)).app (op U)
  let c := (toSheafify (J X) B).app (op U)
  let m := ((presheafToSheaf (J X) Ab).map j).hom.app (op U)
  have ha : b ≫ e.hom.hom.app (op U) = a := congrArg (fun f => f.app (op U))
    (sheafComposeNatTrans_fac (J X) UQ (sheafificationAdjunction (J X) C)
      (sheafificationAdjunction (J X) Ab) P)
  have he : e.hom.hom.app (op U) ≫ e.inv.hom.app (op U) = 𝟙 _ :=
    congrArg (fun f => f.hom.app (op U)) e.hom_inv_id
  have hc : j.app (op U) ≫ c = b ≫ m :=
    congrArg (fun f => f.app (op U)) (toSheafify_naturality (J X) j)
  have hj : j.app (op U) = (extendedRelativeBettiToSupportedSectionsIso X O U n).hom ≫
      (sectionCohomologyPresheafOnOpenIso X K n U).hom := rfl
  change a ≫ (e.inv.hom.app (op U) ≫ (m ≫ w)) =
    (extendedRelativeBettiToSupportedSectionsIso X O U n).hom ≫
    ((sectionCohomologyPresheafOnOpenIso X K n U).hom ≫ (c ≫ w))
  rw [← ha, Category.assoc, ← Category.assoc (e.hom.hom.app (op U)), he, Category.id_comp,
    ← Category.assoc b, ← hc, hj]
  simp only [Category.assoc]

#print axioms relativeBettiToSupportedCohomologySheafIso
#print axioms relativeBettiToSupportedCohomologySheafIso_unit

end

end MumfordUpstream.SupportedSingularCohomologySheaf

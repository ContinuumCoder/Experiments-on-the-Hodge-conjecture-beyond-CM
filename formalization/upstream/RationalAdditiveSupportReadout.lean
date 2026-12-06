import MumfordUpstream.RelativeSheafRationalComplex
import MumfordUpstream.SupportedSingularBettiPullback

/-! The literal relative coefficient comparison uses the same rational
supported-section map as the ambient Betti normalization. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.SupportedSingularCoefficientComparison
open MumfordUpstream.SingularCochainSheafCoefficientPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev U : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev F := U.mapHomologicalComplex (.up ℕ)
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex (.up ℕ)

private abbrev L (X : TopCat.{0}) (O : Opens X) := sheafSectionsSupportedOutside X O
local instance (X : TopCat.{0}) (O : Opens X) : (L X O).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [L,sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev h (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex (.up ℕ))
private abbrev r (X : TopCat.{0}) (O W : Opens X) := SupportedRelativeMap.relativeToSupportedSheafSections Q X O W

/-- The field-valued and additive rational models agree on the support functor. -/
abbrev rationalAdditiveSupportIso (X : TopCat.{0}) (O : Opens X) :=
  ((L X O).mapHomologicalComplex (.up ℕ)).mapIso (singularCochainComplexForgetIso X)

theorem rationalAdditiveSupportReadout (X : TopCat.{0}) (O W : Opens X) :
    relativeToAdditiveSupport X O W ℚ ≫ (E X W).map (rationalAdditiveSupportIso X O).hom =
      F.map (r X O W) ≫ (supportedSingularSectionCochainForgetIso X O W).hom := by
  let e := singularCochainComplexForgetIso X
  let Ev := E X W
  let j := Ev.map ((h X O).app (SheafCochain.singularCochainSheafComplex ℚ X))
  let a := F.map (supportedSingularSheafSectionsInclusion Q X O W)
  let b := (singularSectionCochainForgetIso X W).hom
  let u := supportedSingularSectionCochainForgetIso X O W
  let v := u.hom
  let QF := Mumford.RationalCoefficientSheaves.rationalSheafForget X
  let t := Ev.map ((h X O).app ((QF.mapHomologicalComplex (.up ℕ)).obj (SheafQuasiIso.sheafifiedCochainComplex
      (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularPresheafComplex Q X))))
  have ha : v ≫ j = a ≫ b := supportedSingularSectionCochainForgetIso_inclusion X O W
  let : Mono a := inferInstanceAs (Mono (F.map (supportedSingularSheafSectionsInclusion Q X O W)))
  have hj' : j = u.inv ≫ a ≫ b := by
    rw [← ha]
    exact (u.inv_hom_id_assoc j).symm
  let : Mono j := hj' ▸ inferInstanceAs (Mono (u.inv ≫ a ≫ b))
  apply (cancel_mono j).mp
  have hj : Ev.map (rationalAdditiveSupportIso X O).hom ≫ j = t ≫ b := by
    change Ev.map (rationalAdditiveSupportIso X O).hom ≫
        Ev.map ((h X O).app (SheafCochain.singularCochainSheafComplex ℚ X)) =
      Ev.map ((h X O).app _) ≫ Ev.map e.hom
    rw [← Ev.map_comp,← Ev.map_comp]
    exact congrArg Ev.map ((h X O).naturality e.hom)
  have hr : F.map (r X O W) ≫ a =
      F.map (relativeCochainInclusion Q (TopCat.of W) (relativeOpenSubspace (O : Set X) W)) ≫
        F.map (OpenSheafComparison.singularCochainsToOpenSheafSections Q X W) := by
    rw [← F.map_comp,← F.map_comp]
    exact congrArg F.map (SupportedRelativeMap.relativeToSupportedSheafSections_inclusion Q X O W)
  have hi : relativeToAdditiveSupport X O W ℚ ≫ t = F.map (r X O W) ≫ a :=
    (relativeToAdditiveSupport_inclusion X O W ℚ).trans hr.symm
  calc
    _ = (relativeToAdditiveSupport X O W ℚ ≫ t) ≫ b := by
      rw [Category.assoc,hj,Category.assoc]
    _ = (F.map (r X O W) ≫ a) ≫ b := congrArg (· ≫ b) hi
    _ = _ := by rw [Category.assoc,← ha,Category.assoc]

#print axioms rationalAdditiveSupportReadout

end
end MumfordUpstream.RelativeSheafRationalComplex

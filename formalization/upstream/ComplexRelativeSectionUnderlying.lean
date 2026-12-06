import MumfordUpstream.ComplexSingularSupportForget
import MumfordUpstream.RelativeSheafRationalComplex

/-! The complex-linear comparison of actual relative cochains and
supported sections retains the literal additive relative comparison. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev F := (forget₂ C B).mapHomologicalComplex (.up ℕ)
private abbrev G (X : TopCat.{0}) := (sheafForget X).mapHomologicalComplex (.up ℕ)
private abbrev Z (X : TopCat.{0}) := SheafQuasiIso.sheafifiedCochainComplex (singularPresheafComplex k X)
private abbrev Ev (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex (.up ℕ)
private abbrev V (X : TopCat.{0}) (O W : Opens X) := relativeOpenSubspace (O : Set X) W

variable (X : TopCat.{0}) (O W : Opens X)

private abbrev L := ((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex (.up ℕ)).app
  ((G X).obj (Z X))

/-- The forgetful comparison on the actual section restriction kernels. -/
def supportedSectionsUnderlyingIso :
    F.obj (supportedSingularSheafSections k X O W) ≅
      (Ev X W).obj (additiveSingularSupport X O ℂ) :=
  (Ev X W).mapIso (supportedForgetCochainIso O (Z X))

private theorem supportedSectionsUnderlyingIso_inclusion :
    (supportedSectionsUnderlyingIso X O W).hom ≫ (Ev X W).map (L X O) =
      F.map (supportedSingularSheafSectionsInclusion k X O W) := by
  change (Ev X W).map (supportedForgetCochainIso O (Z X)).hom ≫ (Ev X W).map (L X O) =
    (Ev X W).map ((G X).map (supportedSheafComplexInclusion O (Z X)))
  rw [← Functor.map_comp, supportedForgetCochainIso_inclusion]

/-- The canonical complex-linear map and the literal additive map agree,
before applying cohomology or passing to the derived category. -/
theorem relativeToSupportedSheafSections_underlying :
    F.map (SupportedRelativeMap.relativeToSupportedSheafSections k X O W) ≫
      (supportedSectionsUnderlyingIso X O W).hom =
      relativeToAdditiveSupport X O W ℂ := by
  let e := supportedSingularSheafSectionsIsoKernel k X O W
  have he := supportedSingularSheafSectionsIsoKernel_inclusion k X O W
  let : Mono (supportedSingularSheafSectionsInclusion k X O W) :=
    he ▸ inferInstanceAs (Mono (e.hom ≫ kernel.ι _))
  let : Mono (F.map (supportedSingularSheafSectionsInclusion k X O W)) :=
    Functor.map_mono F _
  let : Mono ((supportedSectionsUnderlyingIso X O W).hom ≫ (Ev X W).map (L X O)) :=
    (supportedSectionsUnderlyingIso_inclusion X O W).symm ▸ inferInstance
  let a := supportedSectionsUnderlyingIso X O W
  have ha : a.inv ≫ (a.hom ≫ (Ev X W).map (L X O)) = (Ev X W).map (L X O) :=
    a.inv_hom_id_assoc _
  let : Mono ((Ev X W).map (L X O)) :=
    ha ▸ inferInstanceAs (Mono (a.inv ≫ (a.hom ≫ (Ev X W).map (L X O))))
  apply (cancel_mono ((Ev X W).map (L X O))).mp
  rw [Category.assoc, supportedSectionsUnderlyingIso_inclusion, ← F.map_comp,
    SupportedRelativeMap.relativeToSupportedSheafSections_inclusion]
  exact (relativeToAdditiveSupport_inclusion X O W ℂ).symm.trans rfl

#print axioms supportedSectionsUnderlyingIso
#print axioms relativeToSupportedSheafSections_underlying

end
end MumfordUpstream.ComplexRegularSupportLine

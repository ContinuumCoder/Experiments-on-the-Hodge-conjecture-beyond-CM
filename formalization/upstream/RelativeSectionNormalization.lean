import OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison

/-! # Normalization of the supported singular section comparison -/

namespace MumfordUpstream.RelativeSectionNormalization

open CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular
open OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison.Singular
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
  (S : Set X) (hS : IsClosed S) (n : ℕ) (W : Opens X)

private abbrev K := SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩
private abbrev P := sectionCohomologyPresheaf X (K X S hS) (n : ℤ)
private abbrev R := supportRelativeCohomologyPresheaf X S n
private abbrev J := Opens.grothendieckTopology X

/-- The supported singular-cochain comparison carries the canonical cocycle
class map to the sheafification unit on the actual relative cohomology presheaf. -/
theorem supportedSingularSectionToRelativeSheaf_square :
    sectionCohomologyToSheafSection X (K X S hS) n W ≫
      (supportedSingularCohomologySheafIsoRelative X S hS n).hom.hom.app (op W) =
    (SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement
      X S hS W n).toAddCommGrpIso.hom ≫ (toSheafify (J X) (R X S n)).app (op W) := by
  let k := K X S hS
  let H := sectionCohomologyPresheafSheafificationIso X k n
  let p := supportedSingularCohomologyPresheafIsoRelative X S hS n
  let s := (presheafToSheaf (J X) AddCommGrpCat).mapIso p
  let a := sectionCohomologyPresheafOnOpenIso X k n W
  let b : (((supportEvaluation X W).mapHomologicalComplex (.up ℤ)).obj k).homology (n : ℤ) ≅ (R X S n).obj (op W) :=
    (SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement
    X S hS W n).toAddCommGrpIso
  let u := (toSheafify (J X) (P X S hS n)).app (op W)
  let v := (toSheafify (J X) (R X S n)).app (op W)
  let h := H.hom.hom.app (op W)
  let g := H.inv.hom.app (op W)
  let f := s.hom.hom.app (op W)
  have h₁ : h ≫ g = 𝟙 _ := congrArg (fun z => z.hom.app (op W)) H.hom_inv_id
  have h₂ : u ≫ f = p.hom.app (op W) ≫ v :=
    (congrArg (fun z => z.app (op W)) (toSheafify_naturality (J X) p.hom)).symm
  have h₃ : a.hom ≫ p.hom.app (op W) = b.hom := by
    change a.hom ≫ a.inv ≫ b.hom = b.hom
    exact a.hom_inv_id_assoc b.hom
  change (a.hom ≫ u ≫ h) ≫ (g ≫ f) = b.hom ≫ v
  calc
    _ = a.hom ≫ (u ≫ ((h ≫ g) ≫ f)) := by simp only [Category.assoc]
    _ = a.hom ≫ (u ≫ f) := by rw [h₁, Category.id_comp]
    _ = a.hom ≫ (p.hom.app (op W) ≫ v) := congrArg (a.hom ≫ ·) h₂
    _ = (a.hom ≫ p.hom.app (op W)) ≫ v := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ v) h₃

#print axioms supportedSingularSectionToRelativeSheaf_square

end

end MumfordUpstream.RelativeSectionNormalization

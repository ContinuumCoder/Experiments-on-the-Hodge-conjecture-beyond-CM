import OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
import OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison

/-! The full-space complex Betti comparison uses the same top-open
cochain map as the underlying additive construction. -/

namespace MumfordUpstream.AbsoluteComplexTopCochains

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev C := ModuleCat.of ℂ ℂ

private theorem singularSheafSectionsRestriction_top_id (X : TopCat.{0}) :
    singularSheafSectionsRestriction C X (homOfLE (le_refl (⊤ : Opens X))) =
      𝟙 (singularSheafSections C X ⊤) := by
  have he : homOfLE (le_refl (⊤ : Opens X)) = 𝟙 (⊤ : Opens X) := Subsingleton.elim _ _
  rw [he]
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [singularSheafSectionsRestriction,op_id,id_f]
  exact (((SheafQuasiIso.sheafifiedCochainComplex
    (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularPresheafComplex C X)).X n).obj).map_id _

theorem singularToInjectiveSections_eq_top (X : TopCat.{0})
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] :
    Functor.singularPullback C (Opens.inclusionTopIso X).hom ≫
      singularCochainsToOpenSheafSections C X ⊤ ≫
        ((FlasqueBiproduct.sections (⊤ : Opens X)).mapHomologicalComplex (.up ℕ)).map (singularSheafToInjective X) =
      singularToInjectiveSections X := by
  have h := singularCochainsToOpenSheafSections_global C X ⊤
  have hi : homOfLE (show (⊤ : Opens X) ≤ ⊤ from le_top) = homOfLE (le_refl (⊤ : Opens X)) :=
    Subsingleton.elim _ _
  rw [hi,singularSheafSectionsRestriction_top_id] at h
  have h' : Functor.singularPullback C (Opens.inclusionTopIso X).hom ≫
      singularCochainsToOpenSheafSections C X ⊤ = LocallyZeroCochains.singularCochainsToSheafSections C X :=
    h.trans (Category.comp_id _)
  unfold singularToInjectiveSections
  rw [← Category.assoc]
  exact congrArg (· ≫ ((FlasqueBiproduct.sections (⊤ : Opens X)).mapHomologicalComplex (.up ℕ)).map
    (singularSheafToInjective X)) h'

#print axioms singularToInjectiveSections_eq_top

end
end MumfordUpstream.AbsoluteComplexTopCochains

import OAI.AlgebraicGeometry.Comparison.Betti.Derived.DerivedSheafBetti
import OAI.AlgebraicGeometry.Comparison.Betti.HomologyExtNaturality

/-! The ordinary Betti comparison reads the same cocycle in the
specified normalized singular injective resolution. -/

namespace MumfordUpstream.SingularDerivedResolutionReadout

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
open HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open Derived.DerivedSheafBetti ConstantSheafSections CochainClasses.Homology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable (T : TopCat.{0}) [StronglyLocallyContractibleSpace T] [MetrizableSpace T]

private abbrev C := ModuleCat.{0} ℂ
private abbrev S := ComplexSheaves T
local instance : HasDerivedCategory.{1} (TopCat.Sheaf C T) := Derived.DerivedSheafBetti.complexSheavesDerived T
local instance : HasExt.{1} (TopCat.Sheaf C T) := Derived.DerivedSheafBetti.complexSheavesExt T
local instance : Linear ℂ (TopCat.Sheaf C T) :=
  inferInstanceAs (Linear ℂ (Sheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℂ)))
private abbrev A := standardConstantSheaf T
private abbrev L := locallyConstantSheaf T
private abbrev I := SingularInjective.singularInjectiveResolution T
private abbrev K := InjectiveHomologyExt.homSectionsComplex (C := S T) (R := ℂ) (I T) (A T)
private abbrev G := FlasqueBiproduct.sections (⊤ : Opens T)
private abbrev P := (G T).mapHomologicalComplex (.up ℕ)
private abbrev B (n : ℕ) := Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n

private abbrev c := OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn T

theorem exists_singularDerived_resolutionCocycle (n : ℕ) (b : B T n) :
    ∃ (z : A T ⟶ (I T).cocomplex.X n) (hz : z ≫ (I T).cocomplex.d n (n+1) = 0),
      (singularDerivedConstantLinearEquiv T n b) ≫
          ((DerivedCategory.singleFunctor (S T) 0).map (c T).hom)⟦(n : ℤ)⟧' =
        ((I T).extMk z (n+1) rfl hz).hom ∧
      (SingularInjective.singularInjectiveSectionsCohomologyIso T n).hom b =
        cochainClass ((P T).obj (I T).cocomplex) n
          (constantHomSectionsEquiv ((I T).cocomplex.X n) z)
          (by
            have ha := constantHomSectionsLinearEquiv_naturality z ((I T).cocomplex.d n (n+1))
            rw [hz,map_zero] at ha
            exact ha.symm) := by
  let I₀ := I T
  let M := K T
  let e₁ := SingularInjective.singularInjectiveSectionsCohomologyIso T n
  let p := constantHomSectionsComplexIso I₀.cocomplex
  let e₂ := (homologyFunctor C (.up ℕ) n).mapIso p
  let τ := (shiftFunctor (DerivedCategory (S T)) (n : ℤ)).mapIso
    ((DerivedCategory.singleFunctor (S T) 0).mapIso (c T))
  obtain ⟨z,hz,hzC⟩ := cochainClass_surjective M n (e₂.inv (e₁.hom b))
  refine ⟨z,hz,?_,?_⟩
  · let E := InjectiveHomologyExt.homologyExtLinearEquiv (C := S T) (R := ℂ) (X := A T) I₀ n
    have hE := HomologyExtNaturality.homologyExtLinearEquiv_class (C := S T) I₀ n z hz (R := ℂ)
    rw [hzC] at hE
    let τ' := (shiftFunctor (DerivedCategory (S T)) (n : ℤ)).mapIso
      ((DerivedCategory.singleFunctor (S T) 0).mapIso (c T).symm)
    let x := (E (e₂.inv (e₁.hom b))).hom
    have hRead :
        Linear.homCongr ℂ (Iso.refl ((DerivedCategory.singleFunctor (S T) 0).obj (A T))) τ' x =
          x ≫ τ'.hom :=
      (Linear.homCongr_apply ℂ (Iso.refl _) τ' x).trans (congrArg (· ≫ τ'.hom) (Category.id_comp x))
    unfold singularDerivedConstantLinearEquiv
    simp only [LinearEquiv.trans_apply]
    change (Linear.homCongr ℂ (Iso.refl _) τ' x) ≫ τ.hom = _
    rw [hRead,Category.assoc,show τ'.hom = τ.inv from rfl,τ.inv_hom_id]
    exact (Category.comp_id x).trans (congrArg Ext.hom hE)
  · have h₁ : e₂.hom (cochainClass M n z hz) = e₁.hom b := by
      rw [hzC]
      exact e₂.inv_hom_id_apply _
    have h₂ := cochainClass_naturality p.hom n z hz
    change e₂.hom (cochainClass M n z hz) = _ at h₂
    exact h₁.symm.trans h₂

#print axioms exists_singularDerived_resolutionCocycle

end
end MumfordUpstream.SingularDerivedResolutionReadout

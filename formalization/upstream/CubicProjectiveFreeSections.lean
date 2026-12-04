import OAI.AlgebraicGeometry.SheafCohomology.Projective.AdditiveCoproductMatrix

/-! # Coordinates of sections of a finite free module sheaf -/

namespace MumfordUpstream.CubicProjectiveFreeSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

def sectionEvaluation (X : Scheme.{0}) (U : X.Opens) : X.Modules ⥤ ModuleCat Γ(X, U) where
  obj M := ModuleCat.of Γ(X, U) Γ(M, U)
  map f := ModuleCat.ofHom (f.val.app (op U)).hom
  map_id M := by ext; rfl
  map_comp f g := by ext; rfl

instance sectionEvaluation_additive (X : Scheme.{0}) (U : X.Opens) :
    (sectionEvaluation X U).Additive where
  map_add := by intros; ext; rfl

private abbrev freeSummands (X : Scheme.{0}) (I : Type) : I → X.Modules :=
  fun _ => SheafOfModules.unit X.ringCatSheaf

def finiteFreeSectionsLinearEquiv (X : Scheme.{0}) (U : X.Opens) (I : Type) [Fintype I] :
    (sectionEvaluation X U).obj (SheafOfModules.free (R := X.ringCatSheaf) I) ≃ₗ[Γ(X, U)] (I → Γ(X, U)) :=
  (AdditiveCoproductSections.additiveCoproductIsoPi (sectionEvaluation X U) (freeSummands X I)).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The tautological free generator evaluates to the corresponding
coordinate vector. -/
theorem finiteFreeSectionsLinearEquiv_generator (X : Scheme.{0}) (U : X.Opens) {I : Type}
    [Fintype I] [DecidableEq I] (j : I) :
    finiteFreeSectionsLinearEquiv X U I
      ((SheafOfModules.freeSection (R := X.ringCatSheaf) j).val (op U)) =
        (Pi.single j 1 : I → Γ(X, U)) := by
  let F := sectionEvaluation X U
  let M := freeSummands X I
  have h (k : I) :
      (finiteFreeSectionsLinearEquiv X U I
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) j).val (op U))) k =
      F.map (Sigma.ι M j ≫ CoproductMatrixComponents.finiteCoproductProjection M k)
        (1 : Γ(X, U)) := by
    have hEval := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply F M
      (F.map (Sigma.ι M j) (1 : Γ(X, U))) k
    rw [F.map_comp]
    exact hEval
  have hπ (k : I) :
      Sigma.ι M j ≫ CoproductMatrixComponents.finiteCoproductProjection M k =
        biproduct.ι M j ≫ biproduct.π M k := by
    rw [CoproductMatrixComponents.finiteCoproductProjection, biproduct.isoCoproduct_inv,
      Sigma.ι_comp_desc_assoc]
  funext k
  rw [h, hπ, biproduct.ι_π]
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Ne.symm h]

#print axioms finiteFreeSectionsLinearEquiv_generator

end

end MumfordUpstream.CubicProjectiveFreeSections

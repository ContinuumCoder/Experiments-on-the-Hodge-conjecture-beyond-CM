import OAI.AlgebraicGeometry.SheafCohomology.Projective.AdditiveCoproductMatrix

/-! Coordinates of sections of a finite free module on a ringed space. -/

namespace MumfordUpstream.RingedFreeSectionGenerators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)

local instance : HasFiniteBiproducts (SheafOfModules.{0} R) := Abelian.hasFiniteBiproducts

private abbrev F (U : Opens X) := SheafOfModules.evaluation.{0} R (op U)
private abbrev summands (I : Type) : I → SheafOfModules.{0} R := fun _ => SheafOfModules.unit R

local instance freeSectionEvaluationAdditive (U : Opens X) : (F R U).Additive := ⟨by intros; rfl⟩

private abbrev gen (U : Opens X) {I : Type} (i : I) :
    (F R U).obj (SheafOfModules.free (R := R) I) :=
  (SheafOfModules.freeSection (R := R) i).val (op U)

/-- The actual section module of a free sheaf in the given open. -/
def ringedFreeSectionsCoordinates (U : Opens X) (I : Type) [Fintype I] :
    (F R U).obj (SheafOfModules.free (R := R) I) ≃ₗ[R.obj.obj (op U)]
      (I → R.obj.obj (op U)) :=
  (AdditiveCoproductSections.additiveCoproductIsoPi (F R U) (summands R I)).toLinearEquiv

theorem ringedFreeSectionsCoordinates_generator (U : Opens X) {I : Type} [Fintype I]
    [DecidableEq I] (i : I) :
    ringedFreeSectionsCoordinates R U I (gen R U i) =
      Pi.single i 1 := by
  let ev := F R U
  let M := summands R I
  have h (j : I) : (ringedFreeSectionsCoordinates R U I
      ((SheafOfModules.freeSection (R := R) i).val (op U))) j =
      ev.map (Sigma.ι M i ≫ CoproductMatrixComponents.finiteCoproductProjection M j)
        (1 : R.obj.obj (op U)) := by
    have he := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply ev M
      (ev.map (Sigma.ι M i) (1 : R.obj.obj (op U))) j
    rw [ev.map_comp]
    exact he
  have hπ (j : I) :
      Sigma.ι M i ≫ CoproductMatrixComponents.finiteCoproductProjection M j =
        biproduct.ι M i ≫ biproduct.π M j := by
    rw [CoproductMatrixComponents.finiteCoproductProjection,biproduct.isoCoproduct_inv,
      Sigma.ι_comp_desc_assoc]
  funext j
  rw [h,hπ,biproduct.ι_π]
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij,Ne.symm hij]

/-- Every section of the actual finite free sheaf is the finite
linear combination of its literal generators with these coordinates. -/
theorem ringedFreeSections_sum_generators (U : Opens X) {I : Type} [Fintype I]
    [DecidableEq I] (s : (F R U).obj (SheafOfModules.free (R := R) I)) :
    ∑ i : I, (ringedFreeSectionsCoordinates R U I s i) •
      gen R U i = s := by
  apply (ringedFreeSectionsCoordinates R U I).injective
  rw [map_sum]
  simp_rw [map_smul,ringedFreeSectionsCoordinates_generator R U]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

#print axioms ringedFreeSections_sum_generators

end
end MumfordUpstream.RingedFreeSectionGenerators

import MumfordUpstream.ProjectiveSimplicialHodgeKernel

/-! The actual augmentation of a simplicial projective scheme supplies
the zeroth-column identity required by its de Rham total complex. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory CategoryTheory.Preadditive Opposite
open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2200000

variable (A : SimplicialObject.Augmented SmoothProjectiveSchemeCat)

abbrev augmentedProjectiveTerm := A.left
abbrev augmentedProjectiveBase : SmoothProjectivePresentation := A.right
abbrev augmentedProjectiveMap : (projectionCover (augmentedProjectiveTerm A)).toOver ⟶
    (augmentedProjectiveBase A).toOver :=
  (A.hom.app (op (SimplexCategory.mk 0))).hom

theorem augmentedProjective_horizontal_zero :
    simplicialProjectiveAugmentation (augmentedProjectiveTerm A) (augmentedProjectiveBase A)
      (augmentedProjectiveMap A) ≫ (projectiveDeRhamDoubleComplex (augmentedProjectiveTerm A)).d 0 1 = 0 := by
  let F := componentDeRhamFunctor
  let S := augmentedProjectiveTerm A
  let C : CosimplicialObject (CochainComplex (ModuleCat ℂ) ℕ) := S.rightOp ⋙ F
  let ε := simplicialProjectiveAugmentation S (augmentedProjectiveBase A) (augmentedProjectiveMap A)
  have hd : (projectiveDeRhamDoubleComplex S).d 0 1 = objD C 0 :=
    CochainComplex.of_d (fun j => C.obj (SimplexCategory.mk j)) (objD C) 0
  change ε ≫ (projectiveDeRhamDoubleComplex S).d 0 1 = 0
  rw [hd,objD,Fin.sum_univ_two,comp_add]
  have hFace (i : Fin 2) : ε ≫ C.δ i =
      F.map (A.hom.app (op (SimplexCategory.mk 1))).op := by
    have h := A.hom.naturality (SimplexCategory.δ i).op
    have h' : S.map (SimplexCategory.δ i).op ≫ A.hom.app (op (SimplexCategory.mk 0)) =
        A.hom.app (op (SimplexCategory.mk 1)) := by
      exact h.trans (Category.comp_id _)
    change F.map (A.hom.app (op (SimplexCategory.mk 0))).op ≫
      F.map (S.map (SimplexCategory.δ i).op).op = _
    rw [← F.map_comp, ← op_comp, h']
  simp only [Fin.val_zero, Fin.val_one, pow_zero,pow_one,one_zsmul,neg_one_zsmul,
    comp_neg,hFace,add_neg_cancel]

#print axioms augmentedProjective_horizontal_zero

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential

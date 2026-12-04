import Mumford.CubicToricSchemeCover

/-! Pullbacks of the glued affine chart inclusions are the spectra
of their common ray faces. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev NewtonOverlap (S T : NewtonFace) := pullback (witnessNewtonFaceOpen S) (witnessNewtonFaceOpen T)

def witnessNewtonOverlapToScheme (S T : NewtonFace) : NewtonOverlap S T ⟶ witnessNewtonScheme :=
  pullback.fst (witnessNewtonFaceOpen S) (witnessNewtonFaceOpen T) ≫ witnessNewtonFaceOpen S

instance (S T : NewtonFace) : IsOpenImmersion (witnessNewtonOverlapToScheme S T) := by
  unfold witnessNewtonOverlapToScheme
  infer_instance

def witnessNewtonOverlapIso (S T : NewtonFace) :
    newtonFaceScheme.obj (faceInter S T) ≅ NewtonOverlap S T :=
  IsOpenImmersion.isoOfRangeEq (witnessNewtonFaceOpen (faceInter S T))
    (witnessNewtonOverlapToScheme S T)
    ((witnessNewtonFaceOpen_inter S T).trans
      (IsOpenImmersion.range_pullback_to_base_of_left (witnessNewtonFaceOpen S)
        (witnessNewtonFaceOpen T)).symm)

theorem witnessNewtonOverlapIso_left (S T : NewtonFace) :
    (witnessNewtonOverlapIso S T).hom ≫ pullback.fst (witnessNewtonFaceOpen S) (witnessNewtonFaceOpen T) =
      newtonFaceScheme.map (homOfLE (faceInter_le_left S T)) := by
  apply (cancel_mono (witnessNewtonFaceOpen S)).mp
  rw [Category.assoc,witnessNewtonFaceOpen_comp]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem witnessNewtonOverlapIso_right (S T : NewtonFace) :
    (witnessNewtonOverlapIso S T).hom ≫ pullback.snd (witnessNewtonFaceOpen S) (witnessNewtonFaceOpen T) =
      newtonFaceScheme.map (homOfLE (faceInter_le_right S T)) := by
  apply (cancel_mono (witnessNewtonFaceOpen T)).mp
  rw [Category.assoc,← pullback.condition,witnessNewtonFaceOpen_comp]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

#print axioms witnessNewtonOverlapIso_left
#print axioms witnessNewtonOverlapIso_right

end
end Mumford.Cubic.Toric

import MumfordUpstream.ProperModificationOpenImage
import MumfordUpstream.ProjectiveCommonResolutionFromGraph

/-! Smooth projective compactifications of a common affine open have
the same ordinary Betti restriction image. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) (n : ℕ) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) n).hom

/-- Both ordinary restriction maps are compared using the normalized
proper pushforward from the same smooth projective graph resolution. -/
theorem restriction_range_eq_of_commonAffineOpen {X Y : Variety} {U : CS}
    (i : U ⟶ X.toOver) (j : U ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hI : IsIntegral U.left) (hA : IsAffine U.left) (hS : Smooth U.hom)
    (n m : ℕ) (hX : n + m = 2 * X.complexDimension)
    (hY : n + m = 2 * Y.complexDimension) :
    (res i n).range = (res j n).range := by
  obtain ⟨D,u,f,g,hu,hf,hg,hF,hG⟩ := projectiveCommonResolutionFromGraph i j hI hA hS
    X.presentation.projective Y.presentation.projective inferInstance inferInstance
  let : IsOpenImmersion u.left := hu
  let : IsIntegral D.toOver.left := D.property
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral Y.toOver.left := Y.property
  let : IsIntegral U.left := hI
  obtain ⟨hfη,hfDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u i f hF
  obtain ⟨hgη,hgDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u j g hG
  have hfPos : 0 < f.left.residueDegree (genericPoint D.carrier) := hfDeg.symm ▸ Nat.zero_lt_one
  have hgPos : 0 < g.left.residueDegree (genericPoint D.carrier) := hgDeg.symm ▸ Nat.zero_lt_one
  have hDim := equal_complexDimension_of_degree f hfη hfPos
  have hD : n + m = 2 * D.complexDimension := by rw [hDim]; exact hX
  exact (restriction_range_eq_of_marked_properModification f u i hF hf hfη hfPos.ne'
    n m hD hX).symm.trans
    (restriction_range_eq_of_marked_properModification g u j hG hg hgη hgPos.ne' n m hD hY)

#print axioms restriction_range_eq_of_commonAffineOpen

end
end Mumford.Betti

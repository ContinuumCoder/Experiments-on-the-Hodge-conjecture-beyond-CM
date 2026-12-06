import MumfordUpstream.ClosedSNCDeRhamColumns
import OAI.AlgebraicGeometry.Comparison.Betti.TotalComplexFunctor

/-! Comparison of the projective smooth-form total complex and global
cochains in the genuine sheaf total complex of an SNC boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex₂
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open Mumford.Betti
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev c := ComplexShape.up ℕ

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)

private abbrev G := D.globalSections.mapHomologicalComplex c
private abbrev S := D.tupleNerve.rightOp ⋙ componentDeRhamFunctor

private theorem columnComparison_natural {m n : SimplexCategory} (f : m ⟶ n) :
    (S D).map f ≫ D.deRhamColumnComparison n =
      D.deRhamColumnComparison m ≫ (G D).map (D.deRhamColumns.map f) := by
  apply HomologicalComplex.hom_ext
  intro q
  simp only [HomologicalComplex.comp_f,Functor.mapHomologicalComplex_map_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change D.deRhamFormLinear n q (componentSmoothPullback (D.tupleMap f) q a) =
    D.deRhamFormLinear m q a ≫ (D.deRhamCoface f).f q
  exact (D.deRhamFormLinear_natural f q a).symm

def CompactSNCBoundary.deRhamBicomplexComparison :
    projectiveDeRhamDoubleComplex D.tupleNerve ⟶
      TotalComplexFunctor.mapBicomplex D.globalSections D.deRhamBicomplex where
  f n := D.deRhamColumnComparison (SimplexCategory.mk n)
  comm' p q h := by
    change p+1 = q at h
    subst q
    have hS : (projectiveDeRhamDoubleComplex D.tupleNerve).d p (p+1) = objD (S D) p :=
      CochainComplex.of_d (fun n => (S D).obj (SimplexCategory.mk n)) (objD (S D)) p
    have hT : D.deRhamBicomplex.d p (p+1) = objD D.deRhamColumns p :=
      CochainComplex.of_d (fun n => D.deRhamColumns.obj (SimplexCategory.mk n)) (objD D.deRhamColumns) p
    change D.deRhamColumnComparison (.mk p) ≫ (G D).map (D.deRhamBicomplex.d p (p+1)) =
      (projectiveDeRhamDoubleComplex D.tupleNerve).d p (p+1) ≫ D.deRhamColumnComparison (.mk (p+1))
    rw [hS,hT]
    simp only [objD,Functor.map_sum,Functor.map_zsmul,Preadditive.comp_sum,Preadditive.sum_comp,
      Preadditive.comp_zsmul,Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun u => ((-1 : ℤ) ^ i.val) • u)
      (columnComparison_natural D (SimplexCategory.δ i)).symm
#print axioms CompactSNCBoundary.deRhamBicomplexComparison
end
end MumfordUpstream.GaussianWeierstrassGraphComparison

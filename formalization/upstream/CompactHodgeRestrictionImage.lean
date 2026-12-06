import MumfordUpstream.ProperModificationOpenImage
import MumfordUpstream.ProjectiveCommonResolutionFromGraph
import MumfordUpstream.SurfaceCorrespondenceHodge

/-! Rational Hodge-class images in the cohomology of a common marked
open agree for smooth projective compactifications. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.GeometricCorrespondences (evenPushforward_eq_native)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev res {X Y : CS} (f : X ⟶ Y) (n : ℕ) :=
  (Functor.singularCohomologyPullback Q (schemeComplexPointsFunctor.map f) n).hom

private theorem res_comp {X Y Z : CS} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    res (f ≫ g) n = (res f n).comp (res g n) := by
  simp only [res, Functor.map_comp, Functor.singularCohomologyPullback_comp, ModuleCat.hom_comp]

abbrev compactHodgeRestrictionImage {U : CS} (X : Variety) (j : U ⟶ X.toOver) (p : ℕ) :=
  (X.rationalHodgeClasses p).map (res j (p+p))

theorem compactHodgeRestrictionImage_eq_of_markedModification {X Y : Variety} {U : CS}
    (f : X.toOver ⟶ Y.toOver) (i : U ⟶ X.toOver) (j : U ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hSquare : IsPullback (𝟙 U.left) i.left j.left f.left) (hProper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (hDegree : f.left.residueDegree (genericPoint X.carrier) ≠ 0)
    (hDim : X.complexDimension = Y.complexDimension) (p : ℕ) (hp : p ≤ Y.complexDimension) :
    compactHodgeRestrictionImage X i p = compactHodgeRestrictionImage Y j p := by
  let n := p + p
  let m := 2 * Y.complexDimension - n
  have hX : n + m = 2 * X.complexDimension := by dsimp [n,m]; omega
  have hY : n + m = 2 * Y.complexDimension := by dsimp [n,m]; omega
  have hpX : p ≤ X.complexDimension := hDim ▸ hp
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let c : ℚ := (f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹
    refine ⟨c • pushforward f n n m hX hY x, ?_, ?_⟩
    · apply (Y.rationalHodgeClasses p).smul_mem
      rw [← LinearMap.congr_fun (evenPushforward_eq_native f hProper p p m (by omega) hX hY) x]
      exact properEvenPushforward_mem_rationalHodgeClasses f hProper p p (by omega) hpX hp x hx
    · exact restriction_eq_normalized_pushforward_of_marked_properModification f i j hSquare
        hProper hη hDegree n m hX hY x
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨pullback f n x, ?_, ?_⟩
    · change X.rationalCohomologyInclusion n (pullback f n x) ∈ X.pureBettiSubspace p p
      have h := ConcreteCategory.congr_hom (X.rationalCohomologyInclusion_pullback f n) x
      exact h.symm ▸ X.complexBettiPullback_mem_pureBettiSubspace f p p hx
    · have hcomp : i ≫ f = j := Over.OverMorphism.ext (hSquare.w.symm.trans (Category.id_comp _))
      change (res i n) (res f n x) = res j n x
      rw [← LinearMap.comp_apply, ← res_comp, hcomp]

theorem compactHodgeRestrictionImage_eq_of_commonOpen {X Y : Variety} {U : CS}
    (i : U ⟶ X.toOver) (j : U ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hI : IsIntegral U.left) (hA : IsAffine U.left) (hS : Smooth U.hom)
    (p : ℕ) (hp : p ≤ X.complexDimension) :
    compactHodgeRestrictionImage X i p = compactHodgeRestrictionImage Y j p := by
  obtain ⟨D,u,f,g,hu,hf,hg,hF,hG⟩ := projectiveCommonResolutionFromGraph i j hI hA hS
    X.presentation.projective Y.presentation.projective inferInstance inferInstance
  let : IsOpenImmersion u.left := hu
  obtain ⟨hfη,hfDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u i f hF
  obtain ⟨hgη,hgDeg⟩ := genericPoint_residueDegree_one_of_markedPullback u j g hG
  have hfPos : 0 < f.left.residueDegree (genericPoint D.carrier) := hfDeg.symm ▸ Nat.zero_lt_one
  have hgPos : 0 < g.left.residueDegree (genericPoint D.carrier) := hgDeg.symm ▸ Nat.zero_lt_one
  have hDimX := equal_complexDimension_of_degree f hfη hfPos
  have hDimY := equal_complexDimension_of_degree g hgη hgPos
  have hpY : p ≤ Y.complexDimension := hDimY ▸ (hDimX.symm ▸ hp)
  exact (compactHodgeRestrictionImage_eq_of_markedModification f u i hF hf hfη hfPos.ne'
    hDimX p hp).symm.trans (compactHodgeRestrictionImage_eq_of_markedModification g u j hG hg hgη
      hgPos.ne' hDimY p hpY)

#print axioms compactHodgeRestrictionImage_eq_of_markedModification
#print axioms compactHodgeRestrictionImage_eq_of_commonOpen

end
end Mumford.Betti

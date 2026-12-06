import MumfordUpstream.ResolvedFourfoldCorrespondenceAction
import MumfordUpstream.ProjectiveSupportedImageDimension
import MumfordUpstream.BirationalPushPull
import MumfordUpstream.SurfaceCorrespondenceHodge
import MumfordUpstream.CurveSurfaceHilbertFamily

/-! The supported diagonal implies the Conte–Murre conclusion for a
rationally connected fourfold. Its component actions factor through
smooth projective varieties of dimension at most three. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Set
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Products.CupCohomology
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd nativeProduct_dim)
open MumfordUpstream.ProjectiveResolutionDimension
open MumfordUpstream.CurveProjectiveHilbertFamilies
open Mumford.Coniveau

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private theorem exists_projectivePadding (E D : Variety) (hE : E.complexDimension = 1) (k : ℕ) :
    ∃ (P : Variety) (u : D.toOver ⟶ P.toOver) (v : P.toOver ⟶ D.toOver),
      u ≫ v = 𝟙 D.toOver ∧ P.complexDimension = D.complexDimension + k := by
  obtain ⟨o⟩ := E.complexPoints_nonempty
  induction k with
  | zero => exact ⟨D,𝟙 _,𝟙 _,Category.id_comp _,(Nat.add_zero _).symm⟩
  | succ k ih =>
    obtain ⟨P,u,v,h,hd⟩ := ih
    let base := Over.mk (𝟙 Foundations.Scheme.ProjectiveSpace.complexBase)
    let c : P.toOver ⟶ base := Over.homMk P.structureMap (Category.comp_id _)
    let j : P.toOver ⟶ (nativeProduct P E).toOver := lift (𝟙 P.toOver) (c ≫ o)
    have hj : j ≫ nativeProductFst P E = 𝟙 P.toOver := lift_fst _ _
    refine ⟨nativeProduct P E,u ≫ j,nativeProductFst P E ≫ v,?_,?_⟩
    · rw [Category.assoc, ← Category.assoc j, hj, Category.id_comp,h]
    · rw [nativeProduct_dim,hd,hE,Nat.add_succ,Nat.add_zero]
      rfl

private theorem resolvedFourfoldPushforward_algebraic {R X : Variety}
    (E : Variety) (hE : E.complexDimension = 1)
    (hR : R.complexDimension = 4) (hX : X.complexDimension = 4)
    (f g : R.toOver ⟶ X.toOver) (hImage : projectiveImageDimension g ≤ 3)
    (x : X.rationalCohomology 4) (hx : x ∈ X.rationalHodgeClasses 2) :
    pushforward g 4 4 4 (by omega) (by omega) (pullback f 4 x) ∈ X.geometricAlgebraicClasses 2 := by
  obtain ⟨T,D,r,a,b,hab,hD,e,he⟩ := exists_projectiveResolvedImageFactorization R X g
  let _ : IsIntegral R.toOver.left := R.property
  let _ : IsIntegral T.toOver.left := T.property
  have hT : T.complexDimension = 4 :=
    (schemeDimension_eq_of_birational r e he).trans (R.complexDimension_eq_transcendenceDimension.symm.trans hR)
  obtain ⟨P,j,q,hjq,hP⟩ := exists_projectivePadding E D hE (3 - D.complexDimension)
  have hP' : P.complexDimension = 3 := by omega
  have hFactor : (a ≫ j) ≫ (q ≫ b) = r ≫ g := by
    rw [Category.assoc, ← Category.assoc j, hjq,Category.id_comp,← hab]
  have hH : pullback (r ≫ f) 4 x ∈ T.rationalHodgeClasses 2 := by
    change T.rationalCohomologyInclusion 4 (pullback (r ≫ f) 4 x) ∈ T.pureBettiSubspace 2 2
    have h := ConcreteCategory.congr_hom (T.rationalCohomologyInclusion_pullback (r ≫ f) 4) x
    exact h.symm ▸ T.complexBettiPullback_mem_pureBettiSubspace (r ≫ f) 2 2 hx
  have hc := fourfoldPushforward_via_threefold_geometric (a ≫ j) (q ≫ b) hT hP' hX _ hH
  rw [hFactor, ← pullback_comp_eval r f 4 x,
    ← pushforward_comp_eval r g 4 4 4 4 (by omega) (by omega) (by omega)] at hc
  have hη := BirationalDegree.Construction.genericPoint_of_partialIso r.left e he
  have hδ := BirationalDegree.Construction.residueDegree_of_partialIso r.left e he
  change r.left.residueDegree (genericPoint T.carrier) = 1 at hδ
  rw [pushforward_pullback_of_genericPoint r (projectiveMap_isProper r) hη 4 4 (by omega) (by omega),
    hδ,Nat.cast_one,one_smul] at hc
  exact hc

/-- The degree-four rational Hodge classes of a rationally connected
fourfold are algebraic given the Bloch–Srinivas supported diagonal. -/
theorem conteMurre_of_bettiDiagonal (h : RationalConnectivityBettiDiagonal)
    (E : Variety) (hE : E.complexDimension = 1) : ConteMurreForRationallyConnectedFourfolds := by
  intro X hX hRC x hx
  classical
  obtain ⟨o,D,z,hS,hz⟩ := h X hRC
  let P := nativeProduct X X
  let p := nativeProductFst X X
  let q := nativeProductSnd X X
  let k := X.complexDimension + X.complexDimension
  have hp : P.complexDimension = k := nativeProduct_dim X X
  have hn : 4 + 4 = 2 * X.complexDimension := by omega
  have ht : (k + 4) + 4 = 2 * P.complexDimension := by omega
  let L : P.rationalCohomology k →ₗ[ℚ] X.rationalCohomology 4 :=
    (pushforward q (k + 4) 4 4 ht hn).comp (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace)
      k 4 |>.flip (pullback p 4 x))
  have he : L (P.rationalCycleClass X.complexDimension z) = x := by
    rw [hz]
    exact projectiveRightDiagonalDifference_acts o 4 4 (by decide) hn x
  have hAlg (Z : DimensionCycleSupport P X.complexDimension) (hZ : Z ∈ z.support) :
      L Z.rationalCycleClass ∈ X.geometricAlgebraicClasses 2 := by
    obtain ⟨R,f,g,hR,hRange,hAct⟩ := resolvedFourfoldCorrespondenceAction X hX hX Z
    have hImage : projectiveImageDimension g ≤ 3 := by
      have hg (y : R.analyticSpace) : pointsMap g y ∈ D.points := by
        obtain ⟨u,hu,heq⟩ := hRange y
        rw [← heq]
        exact hS Z hZ hu
      have ht := projectiveImageDimension_le_of_supported D g hg
      omega
    change pushforward q (k + 4) 4 4 _ _
      (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) k 4 Z.rationalCycleClass
        (pullback p 4 x)) ∈ X.geometricAlgebraicClasses 2
    rw [hAct]
    exact resolvedFourfoldPushforward_algebraic E hE hR hX f g hImage x hx
  have hResult : L (P.rationalCycleClass X.complexDimension z) ∈ X.geometricAlgebraicClasses 2 := by
    rw [P.rationalCycleClass_apply,Finsupp.sum,map_sum]
    apply Submodule.sum_mem
    intro Z hZ
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hAlg Z hZ)
  rw [he] at hResult
  obtain ⟨cycle,hCycle⟩ := hResult
  exact ⟨cycle, by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact hCycle⟩

#print axioms conteMurre_of_bettiDiagonal

end
end Mumford.Betti

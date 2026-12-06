import MumfordUpstream.ConteMurreFromSupportedDiagonal
import MumfordUpstream.RationalConnectivityBettiDiagonalProof

/-! The supported diagonal makes degree two of a rationally
connected projective fourfold entirely of Hodge type (1,1). -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Set
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Products.CupCohomology OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open Mumford.GeometricCorrespondences
  (nativeProduct nativeProductFst nativeProductSnd nativeProduct_dim evenPushforward_eq_native)
open MumfordUpstream.ProjectiveResolutionDimension
open Mumford.Coniveau

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private theorem exists_degreeTwoPadding (E D : Variety) (hE : E.complexDimension = 1) (k : ℕ) :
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
    · rw [nativeProduct_dim,hd,hE,Nat.add_succ]
      rfl

private theorem degreeZero_hodge (P : Variety) (a : P.rationalCohomology 0) :
    a ∈ P.rationalHodgeClasses 0 := by
  let b : P.complexCohomology 0 := P.rationalCohomologyInclusion 0 a
  let i : Bidegree 0 := ⟨(0,0),rfl⟩
  change b ∈ P.pureBettiSubspace 0 0
  apply (hodgePiece_mem_iff_native P 0 i b).mp
  exact (hodgePiece_zero_eq_top P.presentation i).ge (show b ∈ ⊤ from Submodule.mem_top)

private theorem lowerProjectedImage_hodge {R X : Variety}
    (E : Variety) (hE : E.complexDimension = 1)
    (hR : R.complexDimension = 4) (hX : X.complexDimension = 4)
    (f g : R.toOver ⟶ X.toOver) (hImage : projectiveImageDimension g ≤ 3)
    (x : X.rationalCohomology 2) :
    pushforward g 2 2 6 (by omega) (by omega) (pullback f 2 x) ∈ X.rationalHodgeClasses 1 := by
  obtain ⟨T,D,r,a,b,hab,hD,e,he⟩ := exists_projectiveResolvedImageFactorization R X g
  let : IsIntegral R.toOver.left := R.property
  let : IsIntegral T.toOver.left := T.property
  have hT : T.complexDimension = 4 :=
    (schemeDimension_eq_of_birational r e he).trans (R.complexDimension_eq_transcendenceDimension.symm.trans hR)
  obtain ⟨P,j,q,hjq,hP⟩ := exists_degreeTwoPadding E D hE (3 - D.complexDimension)
  have hP' : P.complexDimension = 3 := by omega
  have hFactor : (a ≫ j) ≫ (q ≫ b) = r ≫ g := by
    rw [Category.assoc, ← Category.assoc j, hjq,Category.id_comp,← hab]
  have hProper := projectiveMap_isProper (q ≫ b)
  let u := pushforward (a ≫ j) 2 0 6 (by omega) (by omega) (pullback (r ≫ f) 2 x)
  have hz := properEvenPushforward_mem_rationalHodgeClasses (q ≫ b) hProper 0 1
    (by omega) (by omega) (by omega) u (degreeZero_hodge P u)
  rw [evenPushforward_eq_native (q ≫ b) hProper 0 1 6 (by omega) (by omega) (by omega)] at hz
  change pushforward (q ≫ b) 0 2 6 _ _ u ∈ _ at hz
  dsimp only [u] at hz
  rw [pushforward_comp_eval, hFactor, ← pullback_comp_eval r f 2 x,
    ← pushforward_comp_eval r g 2 2 2 6 (by omega) (by omega) (by omega)] at hz
  have hη := BirationalDegree.Construction.genericPoint_of_partialIso r.left e he
  have hδ := BirationalDegree.Construction.residueDegree_of_partialIso r.left e he
  change r.left.residueDegree (genericPoint T.carrier) = 1 at hδ
  rw [pushforward_pullback_of_genericPoint r (projectiveMap_isProper r) hη 2 6 (by omega) (by omega),
    hδ,Nat.cast_one,one_smul] at hz
  exact hz

theorem rationallyConnected_fourfold_hodgeClasses_one_eq_top
    (E : Variety) (hE : E.complexDimension = 1) (X : Variety) (hX : X.complexDimension = 4)
    (hRC : RationallyConnected X) : X.rationalHodgeClasses 1 = ⊤ := by
  obtain ⟨o,D,z,hS,hz⟩ := rationalConnectivityBettiDiagonal X hRC
  let P := nativeProduct X X
  let p := nativeProductFst X X
  let q := nativeProductSnd X X
  let k := X.complexDimension + X.complexDimension
  have hp : P.complexDimension = k := nativeProduct_dim X X
  have hn : 2 + 6 = 2 * X.complexDimension := by omega
  have ht : (k + 2) + 6 = 2 * P.complexDimension := by omega
  apply top_unique
  intro x _
  let L : P.rationalCohomology k →ₗ[ℚ] X.rationalCohomology 2 :=
    (pushforward q (k + 2) 2 6 ht hn).comp (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace)
      k 2 |>.flip (pullback p 2 x))
  have he : L (P.rationalCycleClass X.complexDimension z) = x := by
    rw [hz]
    exact projectiveRightDiagonalDifference_acts o 2 6 (by decide) hn x
  have hType (Z : DimensionCycleSupport P X.complexDimension) (hZ : Z ∈ z.support) :
      L Z.rationalCycleClass ∈ X.rationalHodgeClasses 1 := by
    obtain ⟨R,f,g,hR,hRange,_,hAct⟩ := resolvedFourfoldCorrespondenceActions X hX hX Z
    have hImage : projectiveImageDimension g ≤ 3 := by
      have hg (y : R.analyticSpace) : pointsMap g y ∈ D.points := by
        obtain ⟨u,hu,heq⟩ := hRange y
        rw [← heq]
        exact hS Z hZ hu
      have ht := projectiveImageDimension_le_of_supported D g hg
      omega
    change pushforward q (k + 2) 2 6 _ _
      (singularCohomologyCup (R := ℚ) (TopCat.of P.analyticSpace) k 2 Z.rationalCycleClass
        (pullback p 2 x)) ∈ _
    rw [hAct x]
    exact lowerProjectedImage_hodge E hE hR hX f g hImage x
  rw [← he,P.rationalCycleClass_apply,Finsupp.sum,map_sum]
  exact Submodule.sum_mem _ fun Z hZ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hType Z hZ)

#print axioms rationallyConnected_fourfold_hodgeClasses_one_eq_top

end
end Mumford.Betti

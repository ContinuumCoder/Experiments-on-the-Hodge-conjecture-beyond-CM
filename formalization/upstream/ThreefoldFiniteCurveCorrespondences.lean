import MumfordUpstream.ThreefoldCurveGeneration
import MumfordUpstream.WeightOneFiniteProduct

/-! # Realizing the threefold Gysin image by a finite family of curve kernels -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A jointly detecting finite family of actual curves suffices to
realize the exact Gysin image of a smooth projective threefold. -/
theorem exists_curve_family_for_threefold_gysin {I : Type} [Fintype I] [DecidableEq I]
    {C : I → Variety} {W X : Variety}
    [∀ i, PathConnectedSpace (C i).analyticSpace] [PathConnectedSpace W.analyticSpace]
    (hC : ∀ i, (C i).complexDimension = 1) (hW : W.complexDimension = 3) (hX : X.complexDimension = 5)
    (g : ∀ i, (C i).toOver ⟶ W.toOver)
    (hg : ∀ x, (∀ i, pullback (g i) 1 x = 0) → x = 0)
    (f : W.toOver ⟶ X.toOver) :
    ∃ Z : ∀ i, CurveCorrespondence (C i) X,
      (sumForward Z).range = (pushforward f 1 5 5 (by simp [hW]) (by simp [hX])).range := by
  let H := canonicalH1 W
  let Hᵢ := fun i => canonicalH1 (C i)
  let J := weightOneFiniteProduct Hᵢ
  let P := finiteProductWeightOnePolarization Hᵢ (fun i => canonicalH1Polarization (C i))
  let v : W.rationalCohomology 1 →ₗ[ℚ] CurveCohomology C := LinearMap.pi fun i => pullback (g i) 1
  have hvi : Function.Injective v := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hv := LinearMap.mem_ker.mp hx
    change x = 0
    exact hg x (fun i => congrFun hv i)
  have hv : IsHodgeMap H J v := by
    intro x hx
    apply (weightOneFiniteProduct_mem_holomorphic Hᵢ _).mpr
    intro i
    have hp : (LinearMap.proj i).comp v = pullback (g i) 1 := rfl
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hp]
    exact pullback_respects_canonical_weightOne (g i) H (Hᵢ i) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ x hx
  obtain ⟨u,hu,hu'⟩ := exists_hodgeMap_extension_of_injective H J H P v hvi hv
    LinearMap.id (isHodgeMap_id H)
  let one (i : I) := LinearMap.single ℚ (fun k => (C k).rationalCohomology 1) i
  have huu (i : I) : IsHodgeMap (Hᵢ i) H (u.comp (one i)) :=
    hu.comp (weightOneFiniteProduct_single_isHodgeMap Hᵢ i)
  choose d hd using fun i => exists_curveDivisorAction_of_canonical_weightOne_map (C i) W (hC i)
    5 (by simp [hW]) (Hᵢ i) H ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (u.comp (one i)) (huu i)
  choose Z hZ using fun i => exists_curve_correspondence_of_threefold_divisor (hC i) hW hX f (d i)
  let A := pushforward f 1 5 5 (by simp [hW]) (by simp [hX])
  have hact (a : CurveCohomology C) : sumForward Z a = A (u a) := by
    simp only [sumForward,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    have hc (i : I) : (Z i).forward (a i) = A (u (one i (a i))) := by
      rw [hZ i,hd i]
      rfl
    simp only [hc,← map_sum]
    rw [show ∑ i, one i (a i) = a by exact LinearMap.sum_single_apply _ a]
  refine ⟨Z,le_antisymm ?_ ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨u a,hact a |>.symm⟩
  · rintro _ ⟨w,rfl⟩
    refine ⟨v w,(hact (v w)).trans ?_⟩
    exact congrArg A (DFunLike.congr_fun hu' w)

#print axioms exists_curve_family_for_threefold_gysin

end

end Mumford.Betti

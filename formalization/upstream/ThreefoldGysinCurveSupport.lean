import MumfordUpstream.ThreefoldCurveDetection
import MumfordUpstream.ThreefoldFiniteCurveCorrespondences
import MumfordUpstream.ProjectiveAnalyticConnected

/-! # Resolved geometric supports produce actual detecting curves -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Every actual smooth projective threefold Gysin image in degree
five is the image of finitely many actual curve correspondences. -/
theorem exists_curve_correspondences_for_any_threefold_gysin {W X : Variety}
    (hW : W.complexDimension = 3) (hX : X.complexDimension = 5) (f : W.toOver ⟶ X.toOver) :
    ∃ (z : RationalDimensionCycle W 2) (C : z.support → Variety)
      (Z : ∀ i, CurveCorrespondence (C i) X),
      (sumForward Z).range = (pushforward f 1 5 5 (by simp [hW]) (by simp [hX])).range := by
  classical
  obtain ⟨z,C,g,hC,hg⟩ := exists_detecting_curve_family_of_threefold W hW
  let : PathConnectedSpace W.analyticSpace := integralProjective_analyticPathConnected W
  let (i : z.support) : PathConnectedSpace (C i).analyticSpace := integralProjective_analyticPathConnected (C i)
  obtain ⟨Z,hZ⟩ := exists_curve_family_for_threefold_gysin hC hW hX g hg f
  exact ⟨z,C,Z,hZ⟩

/-- Finite generation by resolved threefolds supplies the actual
transposes detecting the prescribed subspace of the fivefold. -/
theorem exists_detecting_curve_transposes_of_resolved_supports
    {I : Type} [Fintype I] {W : I → Variety} {X : Variety}
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (hW : ∀ i, (W i).complexDimension = 3) (hX : X.complexDimension = 5)
    (f : ∀ i, (W i).toOver ⟶ X.toOver)
    (r : U →ₗ[ℚ] X.rationalCohomology 5)
    (hgen : ∀ u, ∃ w : ∀ i, (W i).rationalCohomology 1,
      r u = ∑ i, pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX]) (w i))
    (hND : ∀ u : U, (∀ v : U, pairing X 5 5 (by simp [hX]) (r v) (r u) = 0) → u = 0) :
    ∃ (z : ∀ i, RationalDimensionCycle (W i) 2)
      (C : (Σ i, (z i).support) → Variety) (Z : ∀ i, CurveCorrespondence (C i) X),
      Function.Injective ((sumTranspose Z).comp r) := by
  classical
  choose z C Z hZ using fun i => exists_curve_correspondences_for_any_threefold_gysin (hW i) hX (f i)
  let J := Σ i, (z i).support
  let D : J → Variety := fun i => C i.1 i.2
  let Δ : ∀ i, CurveCorrespondence (D i) X := fun i => Z i.1 i.2
  refine ⟨z,D,Δ,sumTranspose_injective_on_generated_subspace Δ hX r ?_ hND⟩
  intro u
  obtain ⟨w,hw⟩ := hgen u
  have hRange (i : I) : pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX]) (w i) ∈
      (sumForward (Z i)).range := by
    rw [hZ]
    exact ⟨w i,rfl⟩
  choose c hc using hRange
  let a : CurveCohomology D := fun j => c j.1 j.2
  refine ⟨a,?_⟩
  have hs : sumForward Δ a = ∑ i, sumForward (Z i) (c i) := by
    simp only [sumForward,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Δ,a]
    exact Fintype.sum_sigma _
  rw [hs]
  exact (Finset.sum_congr rfl fun i _ => hc i).trans hw.symm

#print axioms exists_curve_correspondences_for_any_threefold_gysin
#print axioms exists_detecting_curve_transposes_of_resolved_supports

end

end Mumford.Betti

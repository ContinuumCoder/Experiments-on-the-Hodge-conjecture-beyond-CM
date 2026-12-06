import MumfordUpstream.Mumford1969LeraySupportAssembly
import MumfordUpstream.ThreefoldGysinCurveSupport
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! Degree-five curve generation reduces to lifting the supported image
from a finite family of smooth projective threefolds. -/

namespace Mumford.Mumford1969LeraySupportAssembly

open Mumford.Betti
open Mumford.Coniveau (Support geometricConiveau supportedCohomology
  supportedCohomology_eq_ker supportedCohomology_mono mem_geometricConiveau_iff)
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The entire degree-five coniveau subspace has a common finite
algebraic support on the actual projective variety. -/
theorem exists_support_for_geometricConiveau_five (P : Variety) :
    ∃ A : Support P 2, geometricConiveau P 2 5 ≤ supportedCohomology P A.points 5 := by
  classical
  let N := geometricConiveau P 2 5
  letI : Module.Finite ℚ (P.rationalCohomology 5) := integralProjective_cohomology_finite P 5
  let b := Module.finBasis ℚ N
  have h (i : Fin (Module.finrank ℚ N)) :
      ∃ A : Support P 2, (b i).val ∈ supportedCohomology P A.points 5 := by
    obtain ⟨A,hA⟩ := (mem_geometricConiveau_iff P 2 5 (b i).val).mp (b i).property
    exact ⟨A, by rw [supportedCohomology_eq_ker, LinearMap.mem_ker]; exact hA⟩
  choose A hA using h
  let U : Support P 2 :=
    { index := Σ i, (A i).index
      codimension := fun i => (A i.1).codimension i.2
      codimension_ge := fun i => (A i.1).codimension_ge i.2
      component := fun i => (A i.1).component i.2 }
  let Q := supportedCohomology P U.points 5
  have hU (i : Fin (Module.finrank ℚ N)) : (A i).points ⊆ U.points := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  have hspan : Submodule.span ℚ (Set.range b) ≤ Q.comap N.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact supportedCohomology_mono P (hU i) 5 (hA i)
  rw [b.span_eq] at hspan
  refine ⟨U,fun x hx => ?_⟩
  let y : N := ⟨x,hx⟩
  exact hspan (show y ∈ (⊤ : Submodule ℚ N) from trivial)

/-- It suffices to resolve one finite algebraic support and to lift
its supported Betti image through the degree-five Gysin maps. -/
theorem degreeFiveCurveGeneration_of_resolved_supported_image (P : Variety) (hP : P.complexDimension = 5)
    (hResolve : ∀ A : Support P 2, ∃ (r : ℕ) (W : Fin r → Variety)
      (hW : ∀ i, (W i).complexDimension = 3) (f : ∀ i, (W i).toOver ⟶ P.toOver),
      ∀ x ∈ supportedCohomology P A.points 5, ∃ u : ∀ i, (W i).rationalCohomology 1,
        x = ∑ i, pushforward (f i) 1 5 5 (by simp [hW]) (by simp [hP]) (u i)) :
    DegreeFiveCurveGeneration P := by
  classical
  obtain ⟨A,hA⟩ := exists_support_for_geometricConiveau_five P
  obtain ⟨r,W,hW,f,hf⟩ := hResolve A
  choose z C Z hZ using fun i => exists_curve_correspondences_for_any_threefold_gysin (hW i) hP (f i)
  let J := Σ i, (z i).support
  let e := (Fintype.equivFin J).symm
  let D : J → Variety := fun i => C i.1 i.2
  let Δ : ∀ i, CurveCorrespondence (D i) P := fun i => Z i.1 i.2
  refine ⟨Fintype.card J, D ∘ e, fun i => Δ (e i), ?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := hf x (hA hx)
  have hRange (i : Fin r) : pushforward (f i) 1 5 5 (by simp [hW]) (by simp [hP]) (u i) ∈
      (sumForward (Z i)).range := by
    rw [hZ]
    exact LinearMap.mem_range_self _ _
  choose v hv using hRange
  let a : CurveCohomology D := fun i => v i.1 i.2
  let a' : CurveCohomology (D ∘ e) := fun i => a (e i)
  refine ⟨a',?_⟩
  have hSigma : sumForward Δ a = ∑ i, sumForward (Z i) (v i) := by
    simp only [sumForward,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Δ,a]
    exact Fintype.sum_sigma _
  have hEnum : sumForward (fun i => Δ (e i)) a' = sumForward Δ a := by
    simp only [sumForward,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,a']
    exact Equiv.sum_comp e fun i => (Δ i).forward (a i)
  exact hEnum.trans (hSigma.trans ((Finset.sum_congr rfl fun i _ => hv i).trans hu.symm))

#print axioms exists_support_for_geometricConiveau_five
#print axioms degreeFiveCurveGeneration_of_resolved_supported_image

end
end Mumford.Mumford1969LeraySupportAssembly

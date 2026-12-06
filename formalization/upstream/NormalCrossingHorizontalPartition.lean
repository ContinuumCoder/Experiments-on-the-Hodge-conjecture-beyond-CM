import MumfordUpstream.PartiallySmoothTangentPartition
import MumfordUpstream.VanishingIdealTangentSpace

/-! Smooth local horizontal lifts combine without losing tangency
to any of the marked subsets. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Mumford.Cubic
open scoped Manifold Topology ContDiff

noncomputable section

variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_smoothHorizontalTangentField
    (b : M → ℂ) (Y : J → Set M) (θ : ℂ) {K : Set M} (hK : IsClosed K)
    (hLocal : ∀ x ∈ K,
      ∃ (U : Set M) (_ : IsOpen U) (_ : x ∈ U) (v : (y : M) → TangentSpace I y),
        (∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) y) ∧
        ∀ y ∈ U, mfderiv I 𝓘(ℝ,ℂ) b y (v y) = θ ∧
          ∀ i, y ∈ Y i → v y ∈ tangentOfVanishingIdeal (I := I) (Y i) y) :
    ∃ v : (x : M) → TangentSpace I x,
      (∀ x, ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) ∧
      ∀ x ∈ K, mfderiv I 𝓘(ℝ,ℂ) b x (v x) = θ ∧
        ∀ i, x ∈ Y i → v x ∈ tangentOfVanishingIdeal (I := I) (Y i) x := by
  choose U hU hx v hV hTan using fun x : K => hLocal x.val x.property
  let L (x : M) : Submodule ℝ (TangentSpace I x) :=
    ⨅ i : {i // x ∈ Y i}, tangentOfVanishingIdeal (I := I) (Y i.1) x
  let C (x : M) : Set (TangentSpace I x) := {w | mfderiv I 𝓘(ℝ,ℂ) b x w = θ} ∩ L x
  have hC (x : M) (_ : x ∈ K) : Convex ℝ (C x) := by
    apply Convex.inter _ (Submodule.convex _)
    intro u hu w hw a d _ _ h
    change mfderiv I 𝓘(ℝ,ℂ) b x (a • u + d • w) = θ
    change mfderiv I 𝓘(ℝ,ℂ) b x u = θ at hu
    change mfderiv I 𝓘(ℝ,ℂ) b x w = θ at hw
    rw [map_add,map_smul,map_smul,hu,hw]
    change a • θ + d • θ = θ
    rw [← add_smul,h,one_smul]
  have hCover : K ⊆ ⋃ i, U i := fun x hxK => mem_iUnion.mpr ⟨⟨x,hxK⟩,hx ⟨x,hxK⟩⟩
  have hmem (i : K) (x : M) (hxU : x ∈ U i) (_ : x ∈ K) : v i x ∈ C x := by
    refine ⟨(hTan i x hxU).1,?_⟩
    exact (Submodule.mem_iInf _).mpr (fun k => (hTan i x hxU).2 k.1 k.2)
  obtain ⟨w,hw,hWC⟩ := exists_partiallySmoothTangentSection (R := univ) hK
    U hU hCover C hC v (fun i x hxU _ => hV i x hxU) hmem
  exact ⟨w,fun x => hw x (mem_univ _),fun x hxK => ⟨(hWC x hxK).1,fun i hi =>
    ((Submodule.mem_iInf _).mp (hWC x hxK).2) ⟨i,hi⟩⟩⟩

#print axioms exists_smoothHorizontalTangentField

end
end MumfordUpstream.RelativeBoundaryCoordinates

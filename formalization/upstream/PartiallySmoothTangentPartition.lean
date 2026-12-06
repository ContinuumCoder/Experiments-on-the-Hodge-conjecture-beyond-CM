import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A partition of unity can combine vector fields that are smooth
off a closed set and satisfy convex constraints on the covered space. -/

namespace Mumford.Cubic

open Set Filter Bundle Function
open scoped Topology Manifold ContDiff

noncomputable section

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Weighted sums of local tangent vectors preserve any convex fibrewise
constraint on the closed set covered by the partition. -/
theorem exists_partiallySmoothTangentSection {K R : Set M} (hK : IsClosed K)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hCover : K ⊆ ⋃ i, U i)
    (C : (x : M) → Set (TangentSpace I x)) (hC : ∀ x ∈ K, Convex ℝ (C x))
    (V : ι → (x : M) → TangentSpace I x)
    (hV : ∀ i (x : M), x ∈ U i → x ∈ R →
      CMDiffAt 1 (fun y => (⟨y,V i y⟩ : TangentBundle I M)) x)
    (hVC : ∀ i (x : M), x ∈ U i → x ∈ K → V i x ∈ C x) :
    ∃ v : (x : M) → TangentSpace I x,
      (∀ x ∈ R, CMDiffAt 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) ∧
      ∀ x ∈ K, v x ∈ C x := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK U hU hCover
  let F (i : ι) (x : M) := ρ i x • V i x
  have hLF : LocallyFinite (fun i => {x : M | F i x ≠ 0}) :=
    ρ.locallyFinite.subset (fun i _ hx => left_ne_zero_of_smul hx)
  let v (x : M) := ∑ᶠ i, F i x
  refine ⟨v,fun x hx => ?_,fun x hx => ?_⟩
  · apply ContMDiffAt.finsum_section_of_locallyFinite hLF
    intro i
    by_cases hts : x ∈ tsupport (ρ i)
    · exact ((ρ i).contMDiff.contMDiffAt.of_le (by simp)).smul_section (hV i x (hρ i hts) hx)
    · have hneigh : ∀ᶠ y : M in 𝓝 x, y ∉ tsupport (ρ i) :=
        (isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hts
      have hzero := (contMDiff_zeroSection (IB := I) (n := 1) (F := E) ℝ
        (TangentSpace I (M := M))).contMDiffAt (x := x)
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hneigh] with y hy
      simp [F,image_eq_zero_of_notMem_tsupport hy,zeroSection]
  · apply (hC x hx).finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one hx)
    intro i hρi
    exact hVC i x (hρ i (subset_closure (mem_support.mpr hρi))) hx

#print axioms exists_partiallySmoothTangentSection

end
end Mumford.Cubic

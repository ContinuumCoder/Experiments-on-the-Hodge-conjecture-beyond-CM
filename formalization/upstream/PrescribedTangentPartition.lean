import MumfordUpstream.PartiallySmoothTangentPartition

/-! Fix a local tangent field on each of several disjoint closed
neighborhoods and extend their common constraints by partition of unity. -/

namespace Mumford.Cubic

open Function Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

variable {E H M J : Type*} [Finite J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 3100000 in
theorem exists_partiallySmoothTangentSection_prescribed
    (K : Set M) (hK : IsClosed K) (R : Set M)
    (H : (x : M) → Set (TangentSpace I x)) (hH : ∀ x ∈ K, Convex ℝ (H x))
    (U C : J → Set M) (hU : ∀ j, IsOpen (U j)) (hDis : Pairwise (Disjoint on U))
    (hC : ∀ j, IsClosed (C j)) (hCU : ∀ j, C j ⊆ U j)
    (w : J → (x : M) → TangentSpace I x)
    (hw : ∀ j (x : M), x ∈ U j → x ∈ R →
      CMDiffAt 1 (fun y => (⟨y,w j y⟩ : TangentBundle I M)) x)
    (hwH : ∀ j (x : M), x ∈ U j → x ∈ K → w j x ∈ H x)
    (hLoc : ∀ x ∈ K \ (⋃ j, C j), ∃ (V : Set M) (_ : IsOpen V) (_ : x ∈ V)
      (s : (y : M) → TangentSpace I y),
      (∀ y ∈ V, y ∈ R → CMDiffAt 1 (fun z => (⟨z,s z⟩ : TangentBundle I M)) y) ∧
      ∀ y ∈ V, y ∈ K → s y ∈ H y) :
    ∃ v : (x : M) → TangentSpace I x,
      (∀ x ∈ R, CMDiffAt 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) ∧
      (∀ x ∈ K, v x ∈ H x) ∧
      ∀ j (x : M), x ∈ C j → x ∈ K → v x = w j x := by
  let CF := ⋃ j, C j
  have hCF : IsClosed CF := isClosed_iUnion_of_finite hC
  let L := K \ CF
  choose V hV hVL s hs hsH using (fun x : L => hLoc x.val x.property)
  let O : J ⊕ L → Set M := Sum.elim U (fun x => V x ∩ CFᶜ)
  let Vfield (j : J ⊕ L) (x : M) : TangentSpace I x := j.elim (fun j => w j x) (fun j => s j x)
  let H' (x : M) := H x ∩ {v : TangentSpace I x | ∀ j, x ∈ C j → v = w j x}
  have hO (i : J ⊕ L) : IsOpen (O i) := by
    cases i with
    | inl j => exact hU j
    | inr j => exact (hV j).inter hCF.isOpen_compl
  have hCover : K ⊆ ⋃ i, O i := by
    intro x hx
    by_cases h : x ∈ CF
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion_of_mem (.inl j) (hCU j hj)
    · let j : L := ⟨x,hx,h⟩
      exact mem_iUnion_of_mem (.inr j) ⟨hVL j,h⟩
  have hConv (x : M) (hx : x ∈ K) : Convex ℝ (H' x) := by
    refine (hH x hx).inter ?_
    intro a ha b hb c d _ _ hcd j hj
    have ha' := ha j hj
    have hb' := hb j hj
    rw [ha',hb',← add_smul,hcd,one_smul]
  have hSmooth (i : J ⊕ L) (x : M) (hi : x ∈ O i) (hx : x ∈ R) :
      CMDiffAt 1 (fun y => (⟨y,Vfield i y⟩ : TangentBundle I M)) x := by
    cases i with
    | inl j => exact hw j x hi hx
    | inr j => exact hs j x hi.1 hx
  have hAllowed (i : J ⊕ L) (x : M) (hi : x ∈ O i) (hx : x ∈ K) : Vfield i x ∈ H' x := by
    cases i with
    | inl j =>
      refine ⟨hwH j x hi hx,fun l hl => ?_⟩
      have hel : j = l := by
        by_contra hne
        exact Set.disjoint_left.mp (hDis hne) hi (hCU l hl)
      subst l
      rfl
    | inr j =>
      exact ⟨hsH j x hi.1 hx,fun l hl => (hi.2 (mem_iUnion_of_mem l hl)).elim⟩
  obtain ⟨v,hv,hK'⟩ := exists_partiallySmoothTangentSection (R := R) hK O hO hCover
    H' hConv Vfield hSmooth hAllowed
  exact ⟨v,hv,fun x hx => (hK' x hx).1,fun j x hj hx => (hK' x hx).2 j hj⟩

#print axioms exists_partiallySmoothTangentSection_prescribed

end
end Mumford.Cubic

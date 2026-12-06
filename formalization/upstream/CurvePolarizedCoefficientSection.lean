import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import MumfordUpstream.CurveCoverEquivariantCoefficients

/-! # Equivariant splitting of polarized coefficients

The kernel of a surjection of polarized variations is a subvariation. At a
fiber the orthogonal complement gives a section, and uniqueness on that
complement makes the section commute with transport. This applies to both
coefficient surjections in the support argument over the affine curve.
-/

namespace MumfordUpstream.CurvePolarizedCoefficientSection

open LinearMap

variable {V W Γ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- The section of a polarized quotient commutes with each transport operator
preserving the form and intertwining the quotient map. -/
theorem exists_equivariant_section_of_nondegenerate_kernel
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsRefl) (q : V →ₗ[ℚ] W)
    (hq : Function.Surjective q) (hK : (B.restrict (ker q)).Nondegenerate)
    (ρ : Γ → V ≃ₗ[ℚ] V) (σ : Γ → W ≃ₗ[ℚ] W)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hqρ : ∀ g x, q (ρ g x) = σ g (q x)) :
    ∃ s : W →ₗ[ℚ] V, q.comp s = LinearMap.id ∧
      ∀ g x, s (σ g x) = ρ g (s x) := by
  let K := ker q
  let L := B.orthogonal K
  have hcomp : IsCompl K L := B.isCompl_orthogonal_of_restrict_nondegenerate hB hK
  let f : L →ₗ[ℚ] W := q.comp L.subtype
  have hf : Function.Bijective f := by
    constructor
    · intro x y heq
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hk : (x : V) - y ∈ K := LinearMap.mem_ker.mpr (by
        rw [map_sub, sub_eq_zero]
        exact heq)
      exact Submodule.disjoint_def.mp hcomp.disjoint _ hk (L.sub_mem x.property y.property)
    · intro w
      obtain ⟨x, rfl⟩ := hq w
      obtain ⟨u, v, huv, _⟩ := Submodule.existsUnique_add_of_isCompl hcomp x
      refine ⟨v, ?_⟩
      have hu : q (u : V) = 0 := LinearMap.mem_ker.mp u.property
      change q (v : V) = q x
      simpa only [map_add, hu, zero_add] using congrArg q huv
  let e : L ≃ₗ[ℚ] W := LinearEquiv.ofBijective f hf
  refine ⟨L.subtype.comp e.symm.toLinearMap, ?_, ?_⟩
  · ext w
    exact e.apply_symm_apply w
  · intro g w
    have hmem : ρ g (e.symm w : V) ∈ L := by
      change ∀ v ∈ K, B v (ρ g (e.symm w : V)) = 0
      intro v hv
      let u := (ρ g).symm v
      have hu : ρ g u = v := (ρ g).apply_symm_apply v
      have hku : u ∈ K := LinearMap.mem_ker.mpr (by
        apply (σ g).injective
        rw [← hqρ g u, hu, LinearMap.mem_ker.mp hv, map_zero])
      rw [← hu, hρ g u (e.symm w : V)]
      exact (e.symm w).property u hku
    let w' : L := ⟨ρ g (e.symm w : V), hmem⟩
    have hw' : e w' = σ g w := by
      change q (ρ g (e.symm w : V)) = σ g w
      rw [hqρ g]
      exact congrArg (σ g) (e.apply_symm_apply w)
    have h := congrArg (fun z : L => (z : V)) ((e.symm_apply_eq).2 hw'.symm)
    exact h

open CategoryTheory CurveCoverEquivariantCoefficients

/-- The orthogonal section gives a sheaf section on any cover trivializing
the coefficients, including a cover with an infinite deck group. -/
theorem exists_descendedCoefficientMap_orthogonal_section
    {U S : TopCat.{0}} (p : U ⟶ S) {G : Type} [Group G]
    (deck : G → U ≃ₜ U) (hdeck : ∀ g x, p (deck g x) = p x)
    {M N : ModuleCat.{0} ℚ} [FiniteDimensional ℚ M]
    (ρ : G →* M ≃ₗ[ℚ] M) (σ : G →* N ≃ₗ[ℚ] N)
    (a : M →ₗ[ℚ] N) (ha : ∀ g x, a (ρ g x) = σ g (a x))
    (haSurj : Function.Surjective a) (B : LinearMap.BilinForm ℚ M) (hB : B.IsRefl)
    (hK : (B.restrict (ker a)).Nondegenerate)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ∃ s : descendedCoefficients p deck hdeck N σ ⟶ descendedCoefficients p deck hdeck M ρ,
      s ≫ descendedCoefficientMap p deck hdeck ρ σ a ha = 𝟙 _ := by
  obtain ⟨b, hb, hbρ⟩ := exists_equivariant_section_of_nondegenerate_kernel
    B hB a haSurj hK ρ σ hρ ha
  exact ⟨descendedCoefficientMap p deck hdeck σ ρ b hbρ,
    descendedCoefficientMap_split p deck hdeck ρ σ a ha b hbρ (DFunLike.congr_fun hb)⟩

#print axioms exists_equivariant_section_of_nondegenerate_kernel
#print axioms exists_descendedCoefficientMap_orthogonal_section

end MumfordUpstream.CurvePolarizedCoefficientSection

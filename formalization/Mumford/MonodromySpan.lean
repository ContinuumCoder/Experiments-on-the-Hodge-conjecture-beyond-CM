import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! A coefficient image on a smaller curve open can be compared with
a spanning family on the larger curve open. -/

namespace Mumford

variable {G H V W I : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- If the smaller curve open maps surjectively on monodromy, each
basis vector can be transported by a different path to a sheet of a
finite cover. Invariance of the coefficient image brings all the
vectors back to the same stalk. -/
theorem monodromyCoefficient_surjective (j : H →* G) (hj : Function.Surjective j)
    (ρ : H →* V ≃ₗ[ℚ] V) (σ : G →* W ≃ₗ[ℚ] W) (a : V →ₗ[ℚ] W)
    (ha : ∀ h x, a (ρ h x) = σ (j h) (a x))
    (v : I → W) (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hTransport : ∀ i, ∃ g : G, σ g (v i) ∈ a.range) :
    Function.Surjective a := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨g,x,hx⟩ := hTransport i
  obtain ⟨h,hh⟩ := hj g⁻¹
  refine ⟨ρ h x,?_⟩
  rw [ha,hh,hx]
  change (σ g⁻¹ * σ g) (v i) = v i
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

/-- A quotient of a representation with finite image still has finite
monodromy on the larger open. -/
theorem finite_monodromy_of_surjective_coefficient
    (j : H →* G) (hj : Function.Surjective j)
    (ρ : H →* V ≃ₗ[ℚ] V) (σ : G →* W ≃ₗ[ℚ] W) (a : V →ₗ[ℚ] W)
    (ha : ∀ h x, a (ρ h x) = σ (j h) (a x)) (hρ : (Set.range ρ).Finite)
    (hA : Function.Surjective a) : (Set.range σ).Finite := by
  classical
  let e (u : Set.range ρ) := Classical.choose u.property
  have he (u : Set.range ρ) : ρ (e u) = u.val := Classical.choose_spec u.property
  let f (u : Set.range ρ) := σ (j (e u))
  let : Finite (Set.range ρ) := hρ
  apply (Set.finite_range f).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨h,rfl⟩ := hj g
  let u : Set.range ρ := ⟨ρ h,Set.mem_range_self h⟩
  refine ⟨u,?_⟩
  apply LinearEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := hA z
  change σ (j (e u)) (a x) = σ (j h) (a x)
  rw [← ha,← ha,he]

#print axioms monodromyCoefficient_surjective
#print axioms finite_monodromy_of_surjective_coefficient

end Mumford

import Mathlib.Algebra.Module.ZLattice.Basic

/-! # Integral isometries and finite monodromy

In the support lemma the Tate variation has a positive definite metric and
an integral lattice. An isometry can send each lattice-basis vector to only
finitely many points, which gives finite monodromy.
-/

namespace Mumford

variable {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E] [Finite ι]
    (L : Submodule ℤ E) [DiscreteTopology L] (b : Module.Basis ι ℤ L)

include b

/-- The norm-preserving automorphisms of a discrete lattice with a finite
basis form a finite type. The norm can be that of a positive definite form. -/
theorem finite_latticeIsometries :
    Finite {f : L ≃ₗ[ℤ] L // ∀ x : L, ‖(f x : E)‖ = ‖(x : E)‖} := by
  let S (i : ι) := Metric.closedBall (0 : E) ‖(b i : E)‖ ∩ (L : Set E)
  have hs (i : ι) : (S i).Finite := by
    change (Metric.closedBall (0 : E) ‖(b i : E)‖ ∩ (L.toAddSubgroup : Set E)).Finite
    let : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
  let : ∀ i, Finite (S i) := fun i => (hs i).to_subtype
  let encode (f : {f : L ≃ₗ[ℤ] L // ∀ x : L, ‖(f x : E)‖ = ‖(x : E)‖}) (i : ι) : S i := by
    refine ⟨(f.val (b i) : E), ⟨?_, (f.val (b i)).property⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right, f.property]
  apply Finite.of_injective encode
  intro f g hfg
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  apply Subtype.ext
  exact congrArg (fun a : S i => (a : E)) (congrFun hfg i)

/-- A monodromy action on the lattice preserving the norm has finite image. -/
theorem finite_monodromy_of_lattice_isometries {G : Type*} (ρ : G → L ≃ₗ[ℤ] L)
    (hρ : ∀ γ x, ‖(ρ γ x : E)‖ = ‖(x : E)‖) : (Set.range ρ).Finite := by
  let : Finite {f : L ≃ₗ[ℤ] L // ∀ x : L, ‖(f x : E)‖ = ‖(x : E)‖} :=
    finite_latticeIsometries L b
  exact (Set.finite_range (Subtype.val : {f : L ≃ₗ[ℤ] L // ∀ x : L, ‖(f x : E)‖ = ‖(x : E)‖} → _)).subset
    (by rintro _ ⟨γ, rfl⟩; exact ⟨⟨ρ γ, hρ γ⟩, rfl⟩)

end Mumford

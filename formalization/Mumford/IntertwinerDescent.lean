import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-! # Rational descent of intertwiners

A rational coefficient of a native scalar-extended map is a rational
linear map. Coefficient extraction commutes with all the rational actions,
and at least one coefficient of a nonzero map is nonzero. Finite-dimensional
spaces of rational maps also admit a finite independent test set for any
family of scalar linear equations.
-/

namespace Mumford.IntertwinerDescent

noncomputable section

open Module
open scoped TensorProduct

variable {K U V : Type*} [Field K] [Algebra ℚ K]
variable [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- Extract a rational coefficient from the scalar-extended vector. -/
def coefficientProjection (c : K →ₗ[ℚ] ℚ) : K ⊗[ℚ] V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (TensorProduct.map c LinearMap.id)

@[simp] theorem coefficientProjection_tmul (c : K →ₗ[ℚ] ℚ) (a : K) (v : V) :
    coefficientProjection c (a ⊗ₜ[ℚ] v) = c a • v := by
  simp [coefficientProjection]

theorem coefficientProjection_baseChange (c : K →ₗ[ℚ] ℚ) (f : U →ₗ[ℚ] V) (z : K ⊗[ℚ] U) :
    coefficientProjection c (f.baseChange K z) = f (coefficientProjection c z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a u => simp [LinearMap.baseChange_tmul]
  | add a b ha hb => simp [map_add, ha, hb]

private theorem coordinate_coefficientProjection {ι κ : Type*}
    (b : Basis ι ℚ K) (d : Basis κ ℚ V) (z : K ⊗[ℚ] V) (i : ι) (j : κ) :
    d.repr (coefficientProjection (b.coord i) z) j = (b.tensorProduct d).repr z (i, j) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp [Basis.coord_apply, smul_eq_mul, mul_comm]
  | add a b ha hb => simp [map_add, Finsupp.add_apply, ha, hb]

/-- The rational coefficients jointly separate scalar-extended vectors. -/
theorem exists_nonzero_coefficient (z : K ⊗[ℚ] V) (hz : z ≠ 0) :
    ∃ c : K →ₗ[ℚ] ℚ, coefficientProjection c z ≠ 0 := by
  classical
  by_contra! h
  let b := Basis.ofVectorSpace ℚ K
  let d := Basis.ofVectorSpace ℚ V
  apply hz
  apply (b.tensorProduct d).repr.injective
  apply Finsupp.ext
  rintro ⟨i, j⟩
  rw [← coordinate_coefficientProjection b d z i j, h (b.coord i)]
  simp

/-- Rational linear equations have a nonzero rational solution whenever
the scalar-extended equations have a nonzero solution. -/
theorem exists_nonzero_solution_of_baseChange {ι : Type*} (E : ι → U →ₗ[ℚ] V)
    (z : K ⊗[ℚ] U) (hz : z ≠ 0) (h : ∀ i, (E i).baseChange K z = 0) :
    ∃ u : U, u ≠ 0 ∧ ∀ i, E i u = 0 := by
  obtain ⟨c, hc⟩ := exists_nonzero_coefficient z hz
  refine ⟨coefficientProjection c z, hc, fun i => ?_⟩
  rw [← coefficientProjection_baseChange, h i, map_zero]

/-- A nonzero intertwiner of the actual scalar-extended maps supplies a
nonzero rational intertwiner for the same family of operators. -/
theorem exists_nonzero_intertwiner_of_baseChange {ι : Type*}
    (A : ι → Module.End ℚ U) (B : ι → Module.End ℚ V)
    (T : K ⊗[ℚ] U →ₗ[K] K ⊗[ℚ] V) (hT : T ≠ 0)
    (h : ∀ i, T.comp ((A i).baseChange K) = ((B i).baseChange K).comp T) :
    ∃ S : U →ₗ[ℚ] V, S ≠ 0 ∧ ∀ i, S.comp (A i) = (B i).comp S := by
  have hpure : ∃ u : U, T ((1 : K) ⊗ₜ[ℚ] u) ≠ 0 := by
    by_contra! he
    apply hT
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
      have hscale : a ⊗ₜ[ℚ] u = a • ((1 : K) ⊗ₜ[ℚ] u) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hscale, map_smul, he u, smul_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.zero_apply] at ha hb ⊢; rw [ha, hb, add_zero]
  obtain ⟨u, hu⟩ := hpure
  obtain ⟨c, hc⟩ := exists_nonzero_coefficient (T ((1 : K) ⊗ₜ[ℚ] u)) hu
  let S : U →ₗ[ℚ] V := (coefficientProjection c).comp
    ((T.restrictScalars ℚ).comp (TensorProduct.mk ℚ K U 1))
  refine ⟨S, ?_, fun i => ?_⟩
  · intro hs
    have hu := LinearMap.congr_fun hs u
    change coefficientProjection c (T ((1 : K) ⊗ₜ[ℚ] u)) = 0 at hu
    exact hc hu
  · apply LinearMap.ext
    intro x
    have hi := LinearMap.congr_fun (h i) ((1 : K) ⊗ₜ[ℚ] x)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at hi
    change coefficientProjection c (T ((1 : K) ⊗ₜ[ℚ] (A i) x)) =
      (B i) (coefficientProjection c (T ((1 : K) ⊗ₜ[ℚ] x)))
    rw [hi, coefficientProjection_baseChange]

/-- An irreducible rational source that occurs after scalar extension
embeds into the rational target. -/
theorem exists_injective_intertwiner_of_baseChange {ι : Type*}
    (A : ι → Module.End ℚ U) (B : ι → Module.End ℚ V)
    (hirr : ∀ P : Submodule ℚ U, (∀ i, Set.MapsTo (A i) (P : Set U) (P : Set U)) → P = ⊥ ∨ P = ⊤)
    (T : K ⊗[ℚ] U →ₗ[K] K ⊗[ℚ] V) (hT : T ≠ 0)
    (h : ∀ i, T.comp ((A i).baseChange K) = ((B i).baseChange K).comp T) :
    ∃ S : U →ₗ[ℚ] V, Function.Injective S ∧ ∀ i, S.comp (A i) = (B i).comp S := by
  obtain ⟨S, hS, hintertwine⟩ := exists_nonzero_intertwiner_of_baseChange A B T hT h
  refine ⟨S, ?_, hintertwine⟩
  have hker (i : ι) : Set.MapsTo (A i) (S.ker : Set U) (S.ker : Set U) := by
    intro u hu
    have he := LinearMap.congr_fun (hintertwine i) u
    change S ((A i) u) = (B i) (S u) at he
    change S u = 0 at hu
    change S ((A i) u) = 0
    rw [he, hu, map_zero]
  rcases hirr S.ker hker with hbot | htop
  · exact LinearMap.ker_eq_bot.mp hbot
  · exact (hS (LinearMap.ker_eq_top.mp htop)).elim

private theorem vanishing_iff_span_le_ker {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : ι → M) (q : M →ₗ[ℚ] N) :
    (∀ i, q (f i) = 0) ↔ Submodule.span ℚ (Set.range f) ≤ q.ker := by
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact h i
  · intro h i
    exact h (Set.mem_range_self i)

private theorem vanishing_iff_of_span_eq {ι κ M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : ι → M) (g : κ → M)
    (h : Submodule.span ℚ (Set.range f) = Submodule.span ℚ (Set.range g)) (q : M →ₗ[ℚ] N) :
    (∀ i, q (f i) = 0) ↔ ∀ j, q (g j) = 0 := by
  rw [vanishing_iff_span_le_ker f q, vanishing_iff_span_le_ker g q, h]

/-- A finite independent collection among the given rational Hom equations
tests vanishing both over the rationals and after scalar extension. -/
theorem exists_finite_independent_hom_equations {ι : Type*} [FiniteDimensional ℚ U]
    [FiniteDimensional ℚ V] (E : ι → Module.Dual ℚ (U →ₗ[ℚ] V)) :
    ∃ e : Fin (Module.finrank ℚ (Submodule.span ℚ (Set.range E))) → Module.Dual ℚ (U →ₗ[ℚ] V),
      (∀ j, e j ∈ Set.range E) ∧ LinearIndependent ℚ e ∧
      (∀ f : U →ₗ[ℚ] V, (∀ i, E i f = 0) ↔ ∀ j, e j f = 0) ∧
      (∀ z : K ⊗[ℚ] (U →ₗ[ℚ] V),
        (∀ i, (E i).baseChange K z = 0) ↔ ∀ j, (e j).baseChange K z = 0) := by
  obtain ⟨e, he, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range E)
  refine ⟨e, he, hind, fun f => ?_, fun z => ?_⟩
  · let q : Module.Dual ℚ (U →ₗ[ℚ] V) →ₗ[ℚ] ℚ :=
      { toFun := fun u => u f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact vanishing_iff_of_span_eq E e hspan.symm q
  · let eval : (K ⊗[ℚ] (U →ₗ[ℚ] V) →ₗ[K] K ⊗[ℚ] ℚ) →ₗ[ℚ] K ⊗[ℚ] ℚ :=
      { toFun := fun u => u z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact vanishing_iff_of_span_eq E e hspan.symm (eval.comp (LinearMap.baseChangeHom ℚ K (U →ₗ[ℚ] V) ℚ))

end

end Mumford.IntertwinerDescent

import Mumford.ComplexLinearDescent
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The rational form of a stable matrix-coordinate subspace -/

namespace Mumford.ComplexLinearDescent

open Module Mumford.ComplexFixedField
open scoped TensorProduct

noncomputable section

variable {ι : Type*} [Fintype ι]

private def coordinateMap : (ι → ℚ) →ₗ[ℚ] (ι → ℂ) :=
  LinearMap.pi fun i => (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj i)

/-- The rational coordinate vectors lying in a given complex subspace. -/
def rationalForm (V : Submodule ℂ (ι → ℂ)) : Submodule ℚ (ι → ℚ) :=
  (V.restrictScalars ℚ).comap coordinateMap

def rationalFormInclusion (V : Submodule ℂ (ι → ℂ)) : rationalForm V →ₗ[ℚ] V where
  toFun x := ⟨coordinateMap x.val, x.property⟩
  map_add' _ _ := Subtype.ext (map_add coordinateMap _ _)
  map_smul' _ _ := Subtype.ext (map_smul coordinateMap _ _)

omit [Fintype ι] in
private theorem rationalFormInclusion_value (V : Submodule ℂ (ι → ℂ)) (x : rationalForm V) (i : ι) :
    (rationalFormInclusion V x).val i = algebraMap ℚ ℂ (x.val i) := rfl

omit [Fintype ι] in
private theorem rationalCoordinate_fixed (V : Submodule ℂ (ι → ℂ))
    (hV : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ), x ∈ V → (fun i => σ (x i)) ∈ V)
    {n : ℕ} (p : Fin n → ι) (e : V ≃ₗ[ℂ] (Fin n → ℂ)) (he : ∀ x j, e x j = x.val (p j))
    (q : Fin n → ℚ) (i : ι) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ((e.symm (fun j => algebraMap ℚ ℂ (q j))).val i) = (e.symm (fun j => algebraMap ℚ ℂ (q j))).val i := by
  let x := e.symm (fun j => algebraMap ℚ ℂ (q j))
  let y : V := ⟨fun j => σ (x.val j), hV σ _ x.property⟩
  have hxy : y = x := by
    apply e.injective
    funext j
    rw [he, he]
    change σ (x.val (p j)) = x.val (p j)
    rw [← he x j]
    have hq : e x j = algebraMap ℚ ℂ (q j) := congrFun (e.apply_symm_apply _) j
    rw [hq, σ.commutes]
  exact congrArg (fun z : V => z.val i) hxy

/-- The rational form of a stable complex subspace has a basis with the
same pivot coordinates as the complex subspace. Its coefficient extension
is an actual complex linear equivalence, induced by the native inclusion. -/
theorem exists_rationalForm_baseChange (V : Submodule ℂ (ι → ℂ))
    (hV : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι → ℂ), x ∈ V → (fun i => σ (x i)) ∈ V) :
    ∃ f : (ℂ ⊗[ℚ] rationalForm V) ≃ₗ[ℂ] V,
      ∀ q : rationalForm V, f ((1 : ℂ) ⊗ₜ[ℚ] q) = rationalFormInclusion V q := by
  classical
  obtain ⟨n, p, e, he⟩ := exists_coordinate_equiv V
  let fQ : rationalForm V →ₗ[ℚ] (Fin n → ℚ) := LinearMap.pi fun k =>
    (LinearMap.proj (p k)).comp (rationalForm V).subtype
  have hQ (q : rationalForm V) (j : Fin n) :
      e (rationalFormInclusion V q) j = algebraMap ℚ ℂ (fQ q j) := by
    rw [he, rationalFormInclusion_value]
    rfl
  have hi : Function.Injective fQ := by
    intro x y hxy
    have he' : rationalFormInclusion V x = rationalFormInclusion V y := by
      apply e.injective
      funext j
      rw [hQ, hQ, hxy]
    apply Subtype.ext
    funext i
    apply (algebraMap ℚ ℂ).injective
    exact congrArg (fun v : V => v.val i) he'
  have hs : Function.Surjective fQ := by
    intro q
    let x := e.symm (fun j => algebraMap ℚ ℂ (q j))
    have hR (i : ι) : ∃ r : ℚ, algebraMap ℚ ℂ r = x.val i :=
      (mem_ratRange_iff_fixed _).2 (rationalCoordinate_fixed V hV p e he q i)
    choose r hr using hR
    have hr' : coordinateMap r = x.val := funext hr
    have hrV : r ∈ rationalForm V := by
      change coordinateMap r ∈ V
      rw [hr']
      exact x.property
    refine ⟨⟨r, hrV⟩, ?_⟩
    funext j
    apply (algebraMap ℚ ℂ).injective
    rw [← hQ]
    have hx : rationalFormInclusion V ⟨r, hrV⟩ = x := Subtype.ext hr'
    rw [hx]
    exact congrFun (e.apply_symm_apply _) j
  let eQ := LinearEquiv.ofBijective fQ ⟨hi, hs⟩
  let E₀ := eQ.baseChange ℚ ℂ _ _
  let E₁ := TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin n => ℚ)
  let E₂ := LinearEquiv.piCongrRight (fun _ : Fin n => TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ)
  let f := (E₀.trans (E₁.trans E₂)).trans e.symm
  refine ⟨f, fun q => ?_⟩
  apply e.injective
  funext j
  rw [hQ]
  simp only [f, E₀, E₁, E₂, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_apply, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]
  exact Algebra.smul_def _ _ |>.trans (mul_one _)

#print axioms exists_rationalForm_baseChange

end

end Mumford.ComplexLinearDescent

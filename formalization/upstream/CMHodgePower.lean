import MumfordUpstream.CMHodgeProduct
import MumfordUpstream.AbelianH1Product

/-! # CM field-product models on the cohomology of actual abelian powers -/

namespace Mumford.CMHodgeProduct

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open Mumford.AbelianH1Product Mumford.AbelianProducts

noncomputable section

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Pow (A : AbelianVariety) (r : ℕ) := finiteProduct r (fun _ => A)

private def reindexRows {r n : ℕ} (K : Fin n → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] :
    (Fin r → (∀ i, K i)) ≃ₗ[ℚ]
      (∀ a : Fin (Fintype.card (Fin r × Fin n)), K (((Fintype.equivFin (Fin r × Fin n)).symm a).2)) :=
  let c : (Fin r → ∀ i, K i) ≃ₗ[ℚ] (∀ p : Fin r × Fin n, K p.2) :=
    { toFun := fun x p => x p.1 p.2
      invFun := fun x i j => x (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  c.trans (LinearEquiv.piCongrLeft' ℚ (fun p : Fin r × Fin n => K p.2) (Fintype.equivFin (Fin r × Fin n)))

private theorem reindexRows_mul {r n : ℕ} (K : Fin n → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (x y : Fin r → ∀ i, K i) : reindexRows K (x * y) = reindexRows K x * reindexRows K y := rfl

/-- The actual weight-one Hodge structure of a positive abelian power
inherits the repeated regular field-product model. -/
theorem power_has_model (A : AbelianVariety) (r : ℕ)
    (H : WeightOneHodgeStructure (H1 A)) (J : WeightOneHodgeStructure (H1 (Pow A r)))
    (h₁ : H.holomorphic = A.h1Holomorphic) (j₁ : J.holomorphic = (Pow A r).h1Holomorphic)
    (M : HodgeProduct H) : Nonempty (HodgeProduct J) := by
  let Im := Fin (r + 1) × Fin M.n
  let e := Fintype.equivFin Im
  let K (a : Fin (Fintype.card Im)) := M.K (e.symm a).2
  let pair := finiteProductH1Equiv r (fun _ => A)
  let cmp := pair.trans ((LinearEquiv.piCongrRight fun _ : Fin (r + 1) => M.comparison).trans (reindexRows M.K))
  refine ⟨{ n := Fintype.card Im, K := K, comparison := cmp, hodge := fun a => ?_ }⟩
  let b (i : Fin (r + 1)) : ∀ j, M.K j := (reindexRows M.K).symm a i
  have hInter (i : Fin (r + 1)) :
      (componentH1 r (fun _ => A) i).comp (onProduct K cmp a) =
        (onProduct M.K M.comparison (b i)).comp (componentH1 r (fun _ => A) i) := by
    apply LinearMap.ext
    intro x
    apply M.comparison.injective
    funext j
    let row := LinearEquiv.piCongrRight fun _ : Fin (r + 1) => M.comparison
    have h : reindexRows M.K (row (pair (onProduct K cmp a x))) = a * (cmp x) := by
      change cmp (cmp.symm (a * cmp x)) = _
      exact cmp.apply_symm_apply _
    have hh := congrArg (fun y => (reindexRows M.K).symm y i j) h
    rw [LinearEquiv.symm_apply_apply] at hh
    have hr : (reindexRows M.K).symm (a * cmp x) i j = b i j * M.comparison (pair x i) j := by
      have hp : (reindexRows M.K).symm (a * cmp x) = b * row (pair x) := by
        apply (reindexRows M.K).injective
        rw [LinearEquiv.apply_symm_apply, reindexRows_mul]
        change a * cmp x = reindexRows M.K ((reindexRows M.K).symm a) * cmp x
        rw [LinearEquiv.apply_symm_apply]
      exact congrArg (fun w => w i j) hp
    change M.comparison (pair (onProduct K cmp a x) i) j =
      M.comparison (M.comparison.symm (b i * M.comparison (pair x i))) j
    rw [M.comparison.apply_symm_apply]
    exact hh.trans hr
  intro x hx
  rw [j₁]
  apply (finiteProductH1Equiv_hodge_types r (fun _ => A) _).1.mpr
  intro i
  have he := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) (hInter i)) x
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply] at he
  rw [he, ← h₁]
  exact M.hodge (b i) _ ((h₁.symm ▸ (finiteProductH1Equiv_hodge_types r (fun _ => A) x).1.mp (j₁ ▸ hx) i))

#print axioms power_has_model

end

end Mumford.CMHodgeProduct

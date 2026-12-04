import MumfordUpstream.CubicFacetSpherePeriod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! The Jacobian in the two varying coordinates of the affine sphere
tube. The two axis coordinates are preserved by the chart change. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Matrix Metric Polynomial Set

noncomputable section

/-- Away from the poles the sphere may be written using height and
the value of the face equation, together with the two axis coordinates. -/
def facetSphereLatitude (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (q r s v : ℂ) : ℂ × ℂ :=
  let z := s * u (q,r,v)
  (z, (v - z^2 - φ.eval q - ψ.eval r - δ) / (κ*q*r))

theorem facetSphereTubeCoordinates_eq_latitude (κ δ : ℂ) (φ ψ : ℂ[X])
    (hκ : κ ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (u : ℂ × ℂ × ℂ → ℂ)
    (hU : ∀ x ∈ facetRootDomain R, (u x)^2 = x.2.2 - φ.eval x.1 - ψ.eval x.2.1 - δ)
    (x : FacetSphereTube ρ)
    (hr : (facetSphereTubeCoordinates κ ρ u x).2.2.2 ≠ 0) :
    let y := facetSphereTubeCoordinates κ ρ u x
    (y.1, y.2.1) = facetSphereLatitude κ δ φ ψ u y.2.2.1 y.2.2.2
      (x.2.2.val.2 : ℂ) x.2.1.val := by
  let y := facetSphereTubeCoordinates κ ρ u x
  have hq : y.2.2.1 ≠ 0 := by
    change x.1.val ≠ 0
    intro h
    have he := mem_sphere_zero_iff_norm.mp x.1.property
    rw [h,norm_zero] at he
    exact (ne_of_gt hρ) he.symm
  have he := facetSphereTubeCoordinates_equation κ δ φ ψ hκ hρ hρR u hU x
  change facetEquation κ δ φ ψ y.1 y.2.1 y.2.2.1 y.2.2.2 = x.2.1.val at he
  change (y.1,y.2.1) =
    (y.1, (x.2.1.val - y.1^2 - φ.eval y.2.2.1 - ψ.eval y.2.2.2 - δ) /
      (κ*y.2.2.1*y.2.2.2))
  apply Prod.ext
  · rfl
  · change y.2.1 = _
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hκ hq) hr)).mpr
    unfold facetEquation at he
    linear_combination he

/-- The partial derivatives of the actual complex extension in the
height and equation coordinates, computed before substituting the
real latitude parametrization. -/
def facetSphereLatitudeJacobian (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (q r s v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![deriv (fun x => (facetSphereLatitude κ δ φ ψ u q r x v).1) s,
     deriv (fun x => (facetSphereLatitude κ δ φ ψ u q r s x).1) v;
     deriv (fun x => (facetSphereLatitude κ δ φ ψ u q r x v).2) s,
     deriv (fun x => (facetSphereLatitude κ δ φ ψ u q r s x).2) v]

/-- With the axis coordinates fixed, the actual chart Jacobian is the
chosen square root divided by the product of the two axes. -/
theorem facetSphereLatitudeJacobian_det (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (q r s v : ℂ) (hκqr : κ*q*r ≠ 0)
    (hu : DifferentiableAt ℂ (fun x : ℂ => u (q,r,x)) v) :
    (facetSphereLatitudeJacobian κ δ φ ψ u q r s v).det = u (q,r,v) / (κ*q*r) := by
  let a := u (q,r,v)
  let b := deriv (fun x : ℂ => u (q,r,x)) v
  let c := κ*q*r
  have hsZ : HasDerivAt (fun x => (facetSphereLatitude κ δ φ ψ u q r x v).1) a s := by
    simpa [facetSphereLatitude,a] using (hasDerivAt_id s).mul_const a
  have hvZ : HasDerivAt (fun x => (facetSphereLatitude κ δ φ ψ u q r s x).1) (s*b) v :=
    hu.hasDerivAt.const_mul _
  have hsP : HasDerivAt (fun x => (facetSphereLatitude κ δ φ ψ u q r x v).2)
      (-(2*(s*a)*a)/c) s := by
    have h := ((((hsZ.pow 2).const_sub v).sub_const (φ.eval q)).sub_const
      (ψ.eval r)).sub_const δ |>.div_const c
    convert h using 1
    · rfl
    · simp [facetSphereLatitude, a, mul_assoc, mul_left_comm, mul_comm]
  have hvP : HasDerivAt (fun x => (facetSphereLatitude κ δ φ ψ u q r s x).2)
      ((1-2*(s*a)*(s*b))/c) v := by
    have h := (((((hasDerivAt_id v).sub (hvZ.pow 2)).sub_const (φ.eval q)).sub_const
      (ψ.eval r)).sub_const δ).div_const c
    convert h using 1
    · rfl
    · simp [facetSphereLatitude, a, mul_assoc, mul_left_comm, mul_comm]
  unfold facetSphereLatitudeJacobian
  rw [Matrix.det_fin_two_of, hsZ.deriv, hvZ.deriv, hsP.deriv, hvP.deriv]
  change a * ((1-2*(s*a)*(s*b))/c) - (s*b) * (-(2*(s*a)*a)/c) = a/c
  field_simp
  ring

/-- The full complex coordinate map on a latitude chart. The last two
coordinates are the two axes, which are preserved. -/
def facetSphereLatitudeMap (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : (Fin 2 ⊕ Fin 2) → ℂ) : (Fin 2 ⊕ Fin 2) → ℂ :=
  let y := facetSphereLatitude κ δ φ ψ u (x (.inr 0)) (x (.inr 1))
    (x (.inl 0)) (x (.inl 1))
  Sum.elim ![y.1,y.2] (fun j => x (.inr j))

/-- The partial-derivative matrix in all four complex coordinates. -/
def facetSphereLatitudeFullJacobian (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : (Fin 2 ⊕ Fin 2) → ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun i j => deriv (fun t => facetSphereLatitudeMap κ δ φ ψ u (Function.update x j t) i) (x j)

/-- Since the axis coordinates are unchanged, the full determinant is
the two-variable determinant. -/
theorem facetSphereLatitudeFullJacobian_det (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : (Fin 2 ⊕ Fin 2) → ℂ)
    (hκqr : κ*x (.inr 0)*x (.inr 1) ≠ 0)
    (hu : DifferentiableAt ℂ (fun v : ℂ => u (x (.inr 0),x (.inr 1),v)) (x (.inl 1))) :
    (facetSphereLatitudeFullJacobian κ δ φ ψ u x).det =
      u (x (.inr 0), x (.inr 1), x (.inl 1)) / (κ*x (.inr 0)*x (.inr 1)) := by
  let A := facetSphereLatitudeJacobian κ δ φ ψ u
    (x (.inr 0)) (x (.inr 1)) (x (.inl 0)) (x (.inl 1))
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    deriv (fun t => facetSphereLatitudeMap κ δ φ ψ u (Function.update x (.inr j) t) (.inl i))
      (x (.inr j))
  have hBlock : facetSphereLatitudeFullJacobian κ δ φ ψ u x =
      Matrix.fromBlocks A B 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        fin_cases i <;> fin_cases j <;> simp [A, facetSphereLatitudeFullJacobian, facetSphereLatitudeMap,
          facetSphereLatitudeJacobian, Matrix.fromBlocks_apply₁₁, Function.update_of_ne]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => simp [facetSphereLatitudeFullJacobian, facetSphereLatitudeMap, Matrix.fromBlocks_apply₂₁]
      | inr j =>
        by_cases h : i = j
        · subst j
          simp [facetSphereLatitudeFullJacobian, facetSphereLatitudeMap, Matrix.fromBlocks_apply₂₂]
        · simp [facetSphereLatitudeFullJacobian, facetSphereLatitudeMap, Matrix.fromBlocks_apply₂₂, h,
            Function.update_apply]
  rw [hBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact facetSphereLatitudeJacobian_det κ δ φ ψ u _ _ _ _ hκqr hu

theorem facetSphereLatitudeMap_analyticAt (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : (Fin 2 ⊕ Fin 2) → ℂ)
    (hκqr : κ*x (.inr 0)*x (.inr 1) ≠ 0)
    (hu : AnalyticAt ℂ u (x (.inr 0), x (.inr 1), x (.inl 1))) :
    AnalyticAt ℂ (facetSphereLatitudeMap κ δ φ ψ u) x := by
  let E := (Fin 2 ⊕ Fin 2) → ℂ
  have hCoord (i : Fin 2 ⊕ Fin 2) : AnalyticAt ℂ (fun y : E => y i) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℂ) i).analyticAt x
  have hArgs : AnalyticAt ℂ (fun y : E => (y (.inr 0), y (.inr 1), y (.inl 1))) x :=
    (hCoord _).prod ((hCoord _).prod (hCoord _))
  have hU : AnalyticAt ℂ (fun y : E => u (y (.inr 0), y (.inr 1), y (.inl 1))) x :=
    AnalyticAt.comp (g := u) (f := fun y : E => (y (.inr 0), y (.inr 1), y (.inl 1))) hu hArgs
  have hZ : AnalyticAt ℂ (fun y : E => y (.inl 0) * u (y (.inr 0), y (.inr 1), y (.inl 1))) x :=
    (hCoord _).mul hU
  have hEval (p : ℂ[X]) (i : Fin 2 ⊕ Fin 2) :
      AnalyticAt ℂ (fun y : E => p.eval (y i)) x :=
    AnalyticAt.comp (g := fun w => p.eval w) (f := fun y : E => y i)
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) _ (mem_univ _)) (hCoord i)
  apply AnalyticAt.pi
  intro i
  cases i with
  | inl i =>
    fin_cases i
    · exact hZ
    · exact (((((hCoord (.inl 1)).sub (hZ.pow 2)).sub (hEval φ (.inr 0))).sub
        (hEval ψ (.inr 1))).sub analyticAt_const).div
        ((analyticAt_const.mul (hCoord (.inr 0))).mul (hCoord (.inr 1))) hκqr
  | inr i => exact hCoord _

/-- The partial-derivative matrix computed above is the matrix of the
Fréchet derivative on the actual smooth coordinate chart. -/
theorem facetSphereLatitudeFullJacobian_eq_fderiv (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : (Fin 2 ⊕ Fin 2) → ℂ)
    (hκqr : κ*x (.inr 0)*x (.inr 1) ≠ 0)
    (hu : AnalyticAt ℂ u (x (.inr 0), x (.inr 1), x (.inl 1))) :
    facetSphereLatitudeFullJacobian κ δ φ ψ u x =
      Matrix.of fun i j => fderiv ℂ (facetSphereLatitudeMap κ δ φ ψ u) x (Pi.single j 1) i := by
  ext i j
  let f := facetSphereLatitudeMap κ δ φ ψ u
  have hD := (facetSphereLatitudeMap_analyticAt κ δ φ ψ u x hκqr hu).differentiableAt.hasFDerivAt
  have hLine := (hasDerivAt_update x j (x j))
  have hD' : HasFDerivAt f (fderiv ℂ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact hD
  have hC := hD'.comp_hasDerivAt (x j) hLine
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℂ) i
  have hComp := p.hasFDerivAt.comp_hasDerivAt (x j) hC
  exact hComp.deriv

#print axioms facetSphereTubeCoordinates_eq_latitude
#print axioms facetSphereLatitudeJacobian_det
#print axioms facetSphereLatitudeFullJacobian_det
#print axioms facetSphereLatitudeFullJacobian_eq_fderiv

end
end MumfordUpstream.CubicFacetPoleResidues

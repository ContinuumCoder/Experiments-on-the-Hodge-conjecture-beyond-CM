import MumfordUpstream.CubicSphereLatitudeJacobian
import MumfordUpstream.CubicSphereBoxAngularJacobian

/-! The complex latitude map in the coordinate order of the actual
real box. The radial coordinate is preserved. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Matrix Polynomial

noncomputable section
set_option maxHeartbeats 1800000

private abbrev Lat := Fin 2 ⊕ Fin 2

private def angularIndexToNat : (Lat ⊕ Unit) → Fin 5
  | .inl (.inl i) => ![3,2] i
  | .inl (.inr i) => ![1,4] i
  | .inr _ => 0

private def angularIndex : (Lat ⊕ Unit) ≃ Fin 5 where
  toFun := angularIndexToNat
  invFun := ![Sum.inr (), Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1),
    Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 1)]
  left_inv a := by
    rcases a with (i | i) | a
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · cases a
      rfl
  right_inv i := by fin_cases i <;> rfl

/-- Input coordinates are `(τ,q,F,s,r)` and output coordinates are
`(τ,q,p,z,r)`. The radial variable and the two axes are preserved. -/
def sphereBoxLatitudeTransition (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : Fin 5 → ℂ) : Fin 5 → ℂ :=
  let a : Lat → ℂ := x ∘ angularIndex ∘ Sum.inl
  (Sum.elim (facetSphereLatitudeMap κ δ φ ψ u a)
    (fun _ : Unit => x 0)) ∘ angularIndex.symm

theorem sphereBoxLatitudeTransition_analyticAt (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : Fin 5 → ℂ)
    (hκqr : κ*x 1*x 4 ≠ 0) (hu : AnalyticAt ℂ u (x 1,x 4,x 2)) :
    AnalyticAt ℂ (sphereBoxLatitudeTransition κ δ φ ψ u) x := by
  let a (x : Fin 5 → ℂ) : Lat → ℂ := x ∘ angularIndex ∘ Sum.inl
  have ha : AnalyticAt ℂ a x := by
    apply AnalyticAt.pi
    intro k
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ)
      (angularIndex (Sum.inl k))).analyticAt x
  have hP : AnalyticAt ℂ (facetSphereLatitudeMap κ δ φ ψ u ∘ a) x :=
    (facetSphereLatitudeMap_analyticAt κ δ φ ψ u (a x) hκqr hu).comp ha
  apply AnalyticAt.pi
  intro k
  rcases hk : angularIndex.symm k with i | j
  · have hk' : (fun y => sphereBoxLatitudeTransition κ δ φ ψ u y k) =
        fun y => (facetSphereLatitudeMap κ δ φ ψ u (a y)) i := by
      funext y
      simp [sphereBoxLatitudeTransition, hk, a]
    rw [hk']
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Lat => ℂ) i).analyticAt _).comp hP
  · have hk' : (fun y => sphereBoxLatitudeTransition κ δ φ ψ u y k) =
        fun y : Fin 5 → ℂ => y 0 := by
      funext y
      simp [sphereBoxLatitudeTransition, hk]
    rw [hk']
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt x

private theorem complexPartial_eq_fderiv {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {x : Fin n → ℂ} (h : DifferentiableAt ℂ f x) (i j : Fin n) :
    deriv (fun t => f (Function.update x j t) i) (x j) =
      fderiv ℂ f x (Pi.single j 1) i := by
  have hD : HasFDerivAt f (fderiv ℂ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact h.hasFDerivAt
  have hLine := hasDerivAt_update x j (x j)
  have hComp := hD.comp_hasDerivAt (x j) hLine
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
  exact (p.hasFDerivAt.comp_hasDerivAt (x j) hComp).deriv

/-- The actual determinant of the latitude transition in the box
coordinate order. The simultaneous reordering of rows and columns
preserves the determinant sign. -/
theorem sphereBoxLatitudeTransition_det (κ δ : ℂ) (φ ψ : ℂ[X])
    (u : ℂ × ℂ × ℂ → ℂ) (x : Fin 5 → ℂ)
    (hκqr : κ*x 1*x 4 ≠ 0) (hu : AnalyticAt ℂ u (x 1,x 4,x 2)) :
    (Matrix.of (fun i j => fderiv ℂ (sphereBoxLatitudeTransition κ δ φ ψ u) x
      (Pi.single j 1) i)).det = u (x 1,x 4,x 2)/(κ*x 1*x 4) := by
  let a : Lat → ℂ := x ∘ angularIndex ∘ Sum.inl
  let J : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun i j => fderiv ℂ (sphereBoxLatitudeTransition κ δ φ ψ u) x (Pi.single j 1) i
  let A := facetSphereLatitudeFullJacobian κ δ φ ψ u a
  let U := (1 : Matrix Unit Unit ℂ)
  have hD := (sphereBoxLatitudeTransition_analyticAt κ δ φ ψ u x hκqr hu).differentiableAt
  have he₀ : angularIndex (Sum.inr ()) = 0 := rfl
  have hUpdate (i : Lat ⊕ Unit) (v : ℂ) :
      Function.update x (angularIndex i) v ∘ angularIndex ∘ Sum.inl =
        match i with
        | .inl k => Function.update a k v
        | .inr _ => a := by
    funext k
    cases i with
    | inl j => simp [a, Function.update_apply, angularIndex.injective.eq_iff]
    | inr j => simp [a, Function.update_apply, angularIndex.injective.eq_iff]
  have hBlock : J.submatrix angularIndex angularIndex = Matrix.fromBlocks A 0 0 U := by
    ext i j
    change fderiv ℂ (sphereBoxLatitudeTransition κ δ φ ψ u) x
      (Pi.single (angularIndex j) 1) (angularIndex i) = _
    rw [← complexPartial_eq_fderiv hD]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [sphereBoxLatitudeTransition, Matrix.fromBlocks_apply₁₁, A,
          facetSphereLatitudeFullJacobian, Function.comp_apply, hUpdate (.inl j), a]
      | inr j =>
        cases j
        simp [sphereBoxLatitudeTransition, Matrix.fromBlocks_apply₁₂, Function.comp_apply,
          hUpdate (.inr ())]
    | inr i =>
      cases i
      cases j with
      | inl j =>
        have hneq : (0 : Fin 5) ≠ angularIndex (Sum.inl j) := by
          rw [← he₀]
          intro h
          cases angularIndex.injective h
        simp [sphereBoxLatitudeTransition, Matrix.fromBlocks_apply₂₁, Function.comp_apply,
          Function.update_of_ne hneq]
      | inr j =>
        cases j
        simp only [sphereBoxLatitudeTransition, Matrix.fromBlocks_apply₂₂, Function.comp_apply,
          Equiv.symm_apply_apply, Sum.elim_inr]
        simp [he₀, U]
  have hAxis : DifferentiableAt ℂ (fun v => u (a (.inr 0),a (.inr 1),v)) (a (.inl 1)) :=
    (AnalyticAt.comp (g := u) (f := fun v : ℂ => (x 1,x 4,v)) hu
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  change J.det = _
  rw [← Matrix.det_submatrix_equiv_self angularIndex J, hBlock,
    Matrix.det_fromBlocks_zero₂₁, show U.det = 1 from Matrix.det_one, mul_one]
  exact facetSphereLatitudeFullJacobian_det κ δ φ ψ u a hκqr hAxis

#print axioms sphereBoxLatitudeTransition_det

/-- The radial scaling in coordinates `(τ,q,p,z,r)`, where the radial
variable is retained in the first entry. -/
def sphereBoxWeightedTransition (x : Fin 5 → ℂ) : Fin 5 → ℂ :=
  fun i => if i = 0 then x 0 else x 0 ^ (![1,1,2,2,1] : Fin 5 → ℕ) i * x i

theorem sphereBoxWeightedTransition_analyticAt (x : Fin 5 → ℂ) :
    AnalyticAt ℂ sphereBoxWeightedTransition x := by
  have h (i : Fin 5) : AnalyticAt ℂ (fun y : Fin 5 → ℂ => y i) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt x
  apply AnalyticAt.pi
  intro i
  by_cases hi : i = 0
  · simpa [sphereBoxWeightedTransition, hi] using h 0
  · simp_rw [sphereBoxWeightedTransition, if_neg hi]
    exact ((h 0).pow ((![1,1,2,2,1] : Fin 5 → ℕ) i)).mul (h i)

/-- The actual radial complex Jacobian in the same coordinate order
as the latitude transition. -/
theorem sphereBoxWeightedTransition_det (x : Fin 5 → ℂ) :
    (Matrix.of (fun i j => fderiv ℂ sphereBoxWeightedTransition x (Pi.single j 1) i)).det = x 0 ^ 6 := by
  let A : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun i j => fderiv ℂ sphereBoxWeightedTransition x (Pi.single j 1) i
  let w : Fin 5 → ℕ := ![1,1,2,2,1]
  have hD := (sphereBoxWeightedTransition_analyticAt x).differentiableAt
  have hA (i j : Fin 5) : A i j =
      deriv (fun t => sphereBoxWeightedTransition (Function.update x j t) i) (x j) :=
    (complexPartial_eq_fderiv hD i j).symm
  have hTri : A.IsLowerTriangular := by
    intro i j hij
    rw [hA]
    have hij' : i < j := hij
    have hj : (0 : Fin 5) ≠ j := ne_of_lt ((Fin.zero_le i).trans_lt hij')
    simp [sphereBoxWeightedTransition, Function.update_of_ne hj, Function.update_of_ne (ne_of_lt hij')]
  have h₀ : A 0 0 = 1 := by
    rw [hA]
    simp [sphereBoxWeightedTransition]
  have hDiag (i : Fin 5) (hi : i ≠ 0) : A i i = x 0 ^ w i := by
    rw [hA]
    simpa [sphereBoxWeightedTransition, hi, Function.update_of_ne (Ne.symm hi), w] using
      (((hasDerivAt_id (x i)).const_mul (x 0 ^ w i)).deriv)
  change A.det = _
  rw [Matrix.det_of_isLowerTriangular _ hTri]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change A 0 0 * (A 1 1 * (A 2 2 * (A 3 3 * A 4 4))) = _
  rw [h₀, hDiag 1 (by decide), hDiag 2 (by decide), hDiag 3 (by decide), hDiag 4 (by decide)]
  change 1 * (x 0 ^ 1 * (x 0 ^ 2 * (x 0 ^ 2 * x 0 ^ 1))) = _
  ring

#print axioms sphereBoxWeightedTransition_det

end
end MumfordUpstream.CubicFacetPoleResidues

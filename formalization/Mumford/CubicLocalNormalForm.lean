import Mumford.CubicAffineTopology

/-! # A transverse complex coordinate on the regular witness chart -/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

theorem exists_strictDerivative_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun y => eval y p) L x ∧
      ∀ j, L (Pi.single j 1) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simpa using (hasStrictFDerivAt_const (c := a) (x := x))
    · intro j; simp
  | add p q hp hq =>
    obtain ⟨P, hp, hP⟩ := hp
    obtain ⟨Q, hq, hQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simpa only [map_add, Pi.add_def] using hp.add hq
    · intro j
      simp [hP, hQ]
  | mul_X p i hp =>
    obtain ⟨P, hp, hP⟩ := hp
    let E := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i
    refine ⟨eval x p • E + x i • P, ?_, ?_⟩
    · simpa only [map_mul, eval_X, Pi.mul_def, E, ContinuousLinearMap.proj_apply] using
        hp.mul E.hasStrictFDerivAt
    · intro j
      by_cases h : i = j
      · subst i
        simp [E, hP, smul_eq_mul]
      · simp [E, hP, pderiv_X_of_ne h, Pi.single_eq_of_ne h, smul_eq_mul]

def replaceCoordinate {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : ι → ℂ :=
  fun j => if j = i then f x else x j

private theorem replaceCoordinate_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (L : (ι → ℂ) →L[ℂ] ℂ)
    (hL : L (Pi.single i 1) ≠ 0) : Function.Injective (replaceCoordinate i L) := by
  intro x y hxy
  have h (j : ι) : replaceCoordinate i L x j = replaceCoordinate i L y j := congrFun hxy j
  have hLxy : L x = L y := by simpa [replaceCoordinate] using h i
  have hdiff : x - y = (x i - y i) • Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · have he : x j = y j := by simpa [replaceCoordinate, hj] using h j
      simp [he, Pi.single_eq_of_ne hj]
  have hzero : (x i - y i) * L (Pi.single i 1) = 0 := by
    have hc := congrArg L hdiff
    simpa [map_sub, hLxy, smul_eq_mul, map_smul] using hc.symm
  have hii : x i = y i := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hL)
  funext j
  by_cases hj : j = i
  · simpa [hj] using hii
  · simpa [replaceCoordinate, hj] using h j

/-- Replacing one coordinate by a function transverse to that coordinate
gives an invertible strict derivative. -/
theorem replaceCoordinate_hasStrictFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℂ) → ℂ} {L : (ι → ℂ) →L[ℂ] ℂ}
    (x : ι → ℂ) (i : ι) (hL : HasStrictFDerivAt F L x) (hi : L (Pi.single i 1) ≠ 0) :
    ∃ g : (ι → ℂ) ≃L[ℂ] (ι → ℂ),
      HasStrictFDerivAt (replaceCoordinate i F) (g : (ι → ℂ) →L[ℂ] (ι → ℂ)) x := by
  let f := replaceCoordinate i F
  let M := ContinuousLinearMap.pi fun j : ι =>
    if j = i then L else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j
  have hM (y : ι → ℂ) : M y = replaceCoordinate i L y := by
    funext j
    by_cases hj : j = i <;> simp [M, replaceCoordinate, hj]
  have hMi : Function.Injective M := by
    intro a b h
    apply replaceCoordinate_injective i L hi
    exact (hM a).symm.trans (h.trans (hM b))
  let g := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hMi, LinearMap.surjective_of_injective hMi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (g : (ι → ℂ) →L[ℂ] (ι → ℂ)) x := by
    change HasStrictFDerivAt f M x
    apply hasStrictFDerivAt_pi''
    intro j
    by_cases hj : j = i
    · subst j
      convert hL using 1 <;> ext y <;> simp [f, M, replaceCoordinate]
    · convert (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).hasStrictFDerivAt
        (x := x) using 1 <;> ext y <;> simp [f, M, replaceCoordinate, hj]
  exact ⟨g, hd⟩

/-- A function with nonzero strict derivative in a coordinate direction
can be used as a local coordinate. -/
theorem transverseCoordinate_localNormalForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℂ) → ℂ} {L : (ι → ℂ) →L[ℂ] ℂ}
    (x : ι → ℂ) (i : ι) (hL : HasStrictFDerivAt F L x) (hi : L (Pi.single i 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ), x ∈ e.source ∧ ∀ y, e y i = F y := by
  let f := replaceCoordinate i F
  obtain ⟨_, hd⟩ := replaceCoordinate_hasStrictFDerivAt x i hL hi
  let e := hd.toOpenPartialHomeomorph f
  refine ⟨e, hd.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro y; change f y i = _; simp [f, replaceCoordinate]

/-- A nonzero algebraic partial derivative gives a topological coordinate in
which the polynomial hypersurface is a coordinate hyperplane. -/
theorem polynomial_zeroLocus_localNormalForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) (hi : eval x (pderiv i p) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ), x ∈ e.source ∧
      (∀ y, e y i = eval y p) ∧ ∀ y, e y i = 0 ↔ eval y p = 0 := by
  obtain ⟨L, hL, hLi⟩ := exists_strictDerivative_eval p x
  obtain ⟨e, he, hh⟩ := transverseCoordinate_localNormalForm x i hL ((hLi i).symm ▸ hi)
  exact ⟨e, he, hh, fun y => by rw [hh]⟩

/-- At every regular point of the actual finite affine chart, the witness
equation is a transverse local coordinate. -/
theorem witnessAffineRegular_localNormalForm (a : WitnessAffine) (ha : a ∉ witnessAffineSingularPoints) :
    ∃ i : Fin 5, ∃ e : OpenPartialHomeomorph WitnessAffineCoordinates WitnessAffineCoordinates,
      a.val ∈ e.source ∧ e a.val i = 0 ∧ ∀ y, e y i = 0 ↔ witnessAffineEquation y = 0 := by
  have h : ∃ i, witnessAffinePartial i a.val ≠ 0 :=
    (not_forall.mp (fun hz => ha ((mem_witnessAffineSingularPoints a).mpr hz)))
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, hSource, _, hE⟩ := polynomial_zeroLocus_localNormalForm witnessAffinePolynomial a.val i hi
  have hE' (y : WitnessAffineCoordinates) : e y i = 0 ↔ witnessAffineEquation y = 0 := by
    simpa only [witnessAffinePolynomial_eval] using hE y
  exact ⟨i, e, hSource, (hE' a.val).mpr a.property, hE'⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency true in
/-- The actual Fréchet derivative of the defining polynomial vanishes
at each of the two singular points of the affine witness chart. -/
theorem witnessAffine_hasFDerivAt_zero (a : WitnessAffine) (ha : a ∈ witnessAffineSingularPoints) :
    HasFDerivAt witnessAffineEquation (0 : WitnessAffineCoordinates →L[ℂ] ℂ) a.val := by
  obtain ⟨L, hL, hpart⟩ := exists_strictDerivative_eval witnessAffinePolynomial a.val
  have hD (j : Fin 5) : L (Pi.single j 1) = 0 := (hpart j).trans
    ((mem_witnessAffineSingularPoints a).mp ha j)
  have hzero : L = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℂ (Fin 5)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact hD j
  rw [hzero] at hL
  exact hL.hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => (witnessAffinePolynomial_eval v).symm)

end

end Mumford.Cubic

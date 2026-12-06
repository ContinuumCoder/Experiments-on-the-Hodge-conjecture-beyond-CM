import Mumford.CubicBranchQuarticPencil
import Mathlib.Algebra.Polynomial.Inductions

/-! Diagonalizing the two projections from a line and from a node in the
branch of the quartic double-solid pencil. -/

namespace Mumford.DoubleSolid

open Mumford.Cubic Mumford.CubicPlaneConfiguration MvPolynomial

noncomputable section

section Quartic

variable {K : Type*} [Field K]

/-- On a plane in the pencil through a line cut by one hyperplane from
each block, the branch quartic is the product of that line with the
residual cubic. -/
theorem branchQuarticPencil_eval_on_plane
    (p : IncidenceIndex → K) (a b t : K) (i j : Fin 4) (x : Fin 4 → K)
    (h : branchLinear p (.inr j) x = t * branchLinear p (.inl i) x) :
    eval x (branchQuarticPencil p a b) =
      branchLinear p (.inl i) x *
        (a * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, branchLinear p (.inl l) x) +
          b * t * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase j, branchLinear p (.inr l) x) := by
  simp only [branchQuarticPencil, branchQuartic, map_add, map_mul, map_prod, eval_C,
    eval_branchLinearPolynomial]
  rw [← Finset.mul_prod_erase Finset.univ (fun l => branchLinear p (.inl l) x) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun l => branchLinear p (.inr l) x) (Finset.mem_univ j), h]
  ring

end Quartic

section Plane

variable {R : Type*} [CommRing R]

def binaryForm (d : ℕ) (a : Fin (d + 1) → R) (x y : R) : R :=
  ∑ i, a i * x^(d-i.val) * y^i.val

def slopeForm {d : ℕ} (a : Fin (d + 1) → R) (t : R) : R :=
  ∑ i, a i * t^i.val

private theorem binaryForm_along_slope (d : ℕ) (a : Fin (d + 1) → R) (x t : R) :
    binaryForm d a x (x*t) = x^d * slopeForm a t := by
  rw [binaryForm, slopeForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  have h : x^(d-i.val) * x^i.val = x^d := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  calc
    _ = (x^(d-i.val) * x^i.val) * (a i * t^i.val) := by ring
    _ = _ := by rw [h]

/-- Write the residual cubic near a common point with the branch line
as the sum of its degree-three, degree-two, and degree-one terms. Along
a line of slope `t`, its double cover has the displayed conic equation
after scaling the double-cover coordinate by the radial coordinate. -/
theorem doublePlane_conic_equation
    (a : Fin 4 → R) (b : Fin 3 → R) (c : Fin 2 → R) (x t y : R) (hx : x ≠ 0)
    [IsDomain R] :
    (x * y)^2 =
        x * (binaryForm 3 a x (x*t) + binaryForm 2 b x (x*t) + binaryForm 1 c x (x*t)) ↔
      y^2 = slopeForm a t * x^2 + slopeForm b t * x + slopeForm c t := by
  rw [binaryForm_along_slope, binaryForm_along_slope, binaryForm_along_slope]
  have h : x * (x^3 * slopeForm a t + x^2 * slopeForm b t + x^1 * slopeForm c t) =
      x^2 * (slopeForm a t * x^2 + slopeForm b t * x + slopeForm c t) := by ring
  rw [h, mul_pow, mul_right_inj' (pow_ne_zero 2 hx)]

end Plane

section ReferenceSlope

variable {K : Type*} [Field K] [Infinite K]

/-- With three distinct branch parameters, a single slope avoids both
the tangent directions at the three reference nodes and coincidences
among the remaining linear factors on their projection lines. -/
theorem exists_referenceConicSlope (z β k : Fin 3 → K) (hz : Function.Injective z)
    (hβ : ∀ i, β i ≠ 0) :
    ∃ u : K, (∀ i, k i - β i * u ≠ 0) ∧
      ∀ i j q : Fin 3, i ≠ j →
        (k i - β i*u) * (β j * (z j-z q)) -
          (k j - β j*u) * (β i * (z i-z q)) ≠ 0 := by
  let intercept (i j q : Fin 3) :=
    k i * (β j * (z j-z q)) - k j * (β i * (z i-z q))
  let slope (i j : Fin 3) := β i * β j * (z i-z j)
  let a (i : Fin 3) := k i / β i
  let b (ijq : Fin 3 × Fin 3 × Fin 3) :=
    -intercept ijq.1 ijq.2.1 ijq.2.2 / slope ijq.1 ijq.2.1
  obtain ⟨u, hu⟩ := ((Set.finite_range a).union (Set.finite_range b)).exists_notMem
  refine ⟨u, ?_, ?_⟩
  · intro i h
    apply hu
    left
    refine ⟨i, (div_eq_iff (hβ i)).mpr ?_⟩
    linear_combination h
  · intro i j q hij h
    apply hu
    right
    refine ⟨(i,j,q), (div_eq_iff (mul_ne_zero (mul_ne_zero (hβ i) (hβ j))
      (sub_ne_zero.mpr (hz.ne hij)))).mpr ?_⟩
    change -intercept i j q = u * slope i j
    dsimp only [intercept, slope]
    linear_combination -h

end ReferenceSlope

theorem conicDiscriminant_of_product {R : Type*} [CommRing R] (e a b c d : R) :
    (e * (a*d + b*c))^2 - 4 * (e*a*b) * (e*c*d) = e^2 * (a*d-b*c)^2 := by
  ring

section SlopePolynomial

open scoped Polynomial

variable {K : Type*} [Field K]

/-- Substitute the line of slope given by the inner polynomial
variable through the point with coordinates `(y, 0)`. -/
def affineNodeSlope (y : K) : MvPolynomial (Fin 2) K →ₐ[K] K[X][X] :=
  aeval ![Polynomial.C (Polynomial.C y) + Polynomial.C Polynomial.X * Polynomial.X, Polynomial.X]

theorem affineNodeSlope_coeff_zero (G : MvPolynomial (Fin 2) K) (y : K) :
    (affineNodeSlope y G).coeff 0 = Polynomial.C (eval ![y,0] G) := by
  let E := Polynomial.evalRingHom (0 : K[X])
  have h : E.comp (affineNodeSlope y).toRingHom = Polynomial.C.comp (eval ![y,0]) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, eval_C]
      change Polynomial.eval (0 : K[X]) (affineNodeSlope y (C a)) = Polynomial.C a
      rw [show affineNodeSlope y (C a) = Polynomial.C (Polynomial.C a) from (affineNodeSlope y).commutes a,
        Polynomial.eval_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, eval_X]
      fin_cases i
      · change (Polynomial.evalRingHom (0 : K[X])) (affineNodeSlope y (X 0)) = Polynomial.C y
        simp [affineNodeSlope]
      · change (Polynomial.evalRingHom (0 : K[X])) (affineNodeSlope y (X 1)) = Polynomial.C 0
        simp [affineNodeSlope]
  exact (Polynomial.coeff_zero_eq_eval_zero _).trans (DFunLike.congr_fun h G)

def affineNodeQuadratic (G : MvPolynomial (Fin 2) K) (y : K) : K[X][X] :=
  (affineNodeSlope y G).divX

/-- The vanishing at the node removes one factor of the radial
coordinate. The other radial factor is the branch line itself. -/
theorem affineNodeSlope_branchFactor (G : MvPolynomial (Fin 2) K) (y : K) (hy : eval ![y,0] G = 0) :
    affineNodeSlope y (X 1 * G) = Polynomial.X ^ 2 * affineNodeQuadratic G y := by
  have h := Polynomial.X_mul_divX_add (affineNodeSlope y G)
  rw [affineNodeSlope_coeff_zero, hy, map_zero, map_zero, add_zero] at h
  rw [map_mul, show affineNodeSlope y (X 1) = Polynomial.X from aeval_X _ _, ← h]
  rw [← mul_assoc, ← pow_two, affineNodeQuadratic]

theorem affineNodeQuadratic_natDegree_le (G : MvPolynomial (Fin 2) K) (y : K)
    (hG : (affineNodeSlope y G).natDegree ≤ 3) : (affineNodeQuadratic G y).natDegree ≤ 2 := by
  rw [affineNodeQuadratic, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  omega

def affineSlopeLineEquation (y t : K) : MvPolynomial (Fin 2) K :=
  X 0 - C y - C t * X 1

def affineSlopeLineRestriction (y t : K) : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  aeval ![Polynomial.C y + Polynomial.C t * Polynomial.X, Polynomial.X]

private abbrev slopeLineRing (y t : K) := MvPolynomial (Fin 2) K ⧸ Ideal.span {affineSlopeLineEquation y t}

/-- The ring of the affine line in a fixed direction through the
indicated point is exactly the radial polynomial ring. -/
def affineSlopeLineEquiv (y t : K) : slopeLineRing y t ≃ₐ[K] K[X] := by
  let A := MvPolynomial (Fin 2) K
  let π : A →ₐ[K] slopeLineRing y t := Ideal.Quotient.mkₐ K _
  let E := affineSlopeLineRestriction y t
  have hzero : E (affineSlopeLineEquation y t) = 0 := by
    simp only [E, affineSlopeLineRestriction, affineSlopeLineEquation, map_sub, map_mul, aeval_X,
      aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    change Polynomial.C y + Polynomial.C t * Polynomial.X -
      Polynomial.C y - Polynomial.C t * Polynomial.X = 0
    ring
  let f : slopeLineRing y t →ₐ[K] K[X] := Ideal.Quotient.liftₐ _ E (by
    change Ideal.span {affineSlopeLineEquation y t} ≤ RingHom.ker E.toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    exact hzero)
  let g : K[X] →ₐ[K] slopeLineRing y t := Polynomial.aeval (π (X 1))
  have hLift (v : A) : f (π v) = E v := rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Polynomial.algHom_ext
    change f (g Polynomial.X) = Polynomial.X
    rw [show g Polynomial.X = π (X 1) from Polynomial.aeval_X _, hLift]
    exact aeval_X _ _
  · have hcomp : (g.comp f).comp π = π := by
      apply MvPolynomial.algHom_ext
      intro i
      change g (f (π (X i))) = π (X i)
      rw [hLift]
      have hZero : E (X 0) = Polynomial.C y + Polynomial.C t * Polynomial.X := aeval_X _ _
      have hOne : E (X 1) = Polynomial.X := aeval_X _ _
      fin_cases i
      · change g (E (X 0)) = π (X 0)
        rw [hZero]
        have hC (a : K) : g (Polynomial.C a) = π (C a) := (g.commutes a).trans (π.commutes a).symm
        have hX : π (affineSlopeLineEquation y t) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        simp only [affineSlopeLineEquation, map_sub, map_mul] at hX
        rw [map_add, map_mul, hC, hC, show g Polynomial.X = π (X 1) from Polynomial.aeval_X _]
        linear_combination -hX
      · change g (E (X 1)) = π (X 1)
        rw [hOne]
        exact Polynomial.aeval_X _
    ext v
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact DFunLike.congr_fun hcomp u

theorem affineSlopeLineEquiv_quotientMap (y t : K) (G : MvPolynomial (Fin 2) K) :
    affineSlopeLineEquiv y t (Ideal.Quotient.mk _ G) = affineSlopeLineRestriction y t G := rfl

theorem affineSlopeLineRestriction_eq_map_affineNodeSlope (y t : K) (G : MvPolynomial (Fin 2) K) :
    affineSlopeLineRestriction y t G = (affineNodeSlope y G).map (Polynomial.evalRingHom t) := by
  let φ : K[X] →ₐ[K] K := Polynomial.aeval t
  have h : affineSlopeLineRestriction y t =
      (Polynomial.mapAlgHom φ).comp (affineNodeSlope y) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, affineSlopeLineRestriction, affineNodeSlope, aeval_X]
    fin_cases i
    · change Polynomial.C y + Polynomial.C t * Polynomial.X =
        (Polynomial.C (Polynomial.C y) + Polynomial.C Polynomial.X * Polynomial.X).map
          (Polynomial.evalRingHom t)
      simp
    · change Polynomial.X = (Polynomial.X : K[X][X]).map (Polynomial.evalRingHom t)
      rw [Polynomial.map_X]
  exact DFunLike.congr_fun h G

#print axioms affineNodeSlope_branchFactor
#print axioms affineSlopeLineEquiv

end SlopePolynomial

#print axioms branchQuarticPencil_eval_on_plane
#print axioms doublePlane_conic_equation
#print axioms exists_referenceConicSlope

end
end Mumford.DoubleSolid

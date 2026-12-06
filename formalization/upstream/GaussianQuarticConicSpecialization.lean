import Mumford.BranchConicDiscriminant
import Mumford.PolynomialFibreCoprimality
import MumfordUpstream.GaussianQuarticConicModel

/-! The coefficients of the conic vary polynomially in the plane and
branch-line parameters. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.DoubleSolid
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)
private abbrev TY := ℂ[X][X]
private abbrev T : TY := Polynomial.C Polynomial.X
private abbrev Y : TY := Polynomial.X
private abbrev cc (z : ℂ) : TY := Polynomial.C (Polynomial.C z)
private abbrev lastThree : Finset (Fin 4) := Finset.univ.erase 0

private abbrev β (p : IncidenceIndex → ℂ) (z : ℂ) := (z-l p)*(z-r p)
private abbrev κ (p : IncidenceIndex → ℂ) (t z : ℂ) := 1 + (z-l p)*((t-1)/(r p-l p))

private def symbolicBranchForm (p : IncidenceIndex → ℂ) (u z : ℂ) : TY[X] :=
  Polynomial.C (cc (β p z) * (cc z - Y)) +
    Polynomial.C (1 + cc ((z-l p)/(r p-l p)) * (T-1) - cc (β p z*u)) * Polynomial.X

private def symbolicResidual (p : IncidenceIndex → ℂ) (c s u : ℂ) : TY[X] :=
  Polynomial.C (cc (c^2*s)) *
    (∏ i ∈ lastThree, symbolicBranchForm p u (p (.inl i))) +
  Polynomial.C (cc (s-1)*T) *
    (∏ i ∈ lastThree, symbolicBranchForm p u (p (.inr i)))

private abbrev ev (t y : ℂ) : TY →+* ℂ :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))

private theorem ev_t (t y : ℂ) : ev t y T = t := by
  simp [ev, T]

private theorem ev_y (t y : ℂ) : ev t y Y = y := by
  simp [ev, Y]

private theorem ev_cc (t y z : ℂ) : ev t y (cc z) = z := by
  simp [ev, cc]

private theorem symbolicBranchForm_map (p : IncidenceIndex → ℂ) (t y u z : ℂ) :
    (symbolicBranchForm p u z).map (ev t y) =
      Polynomial.C (β p z*(z-y)) + Polynomial.C (κ p t z - β p z*u)*Polynomial.X := by
  have hComp : ev t y (1 + cc ((z-l p)/(r p-l p)) * (T-1) - cc (β p z*u)) =
      κ p t z - β p z*u := by
    simp only [map_add, map_mul, map_sub, map_one, ev_cc, ev_t, κ, div_eq_mul_inv]
    ring
  simp only [symbolicBranchForm, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C]
  rw [hComp]
  simp only [map_mul, map_sub, ev_cc, ev_y]

private theorem map_nodeSlope_branchForm (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (t y u z : ℂ) :
    (affineNodeSlope (l p+r p+y)
      (monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial z))).map (Polynomial.evalRingHom u) =
      (symbolicBranchForm p u z).map (ev t y) := by
  let E := affineSlopeLineRestriction (l p+r p+y) u
  rw [← affineSlopeLineRestriction_eq_map_affineNodeSlope, symbolicBranchForm_map,
    monicPlaneRestriction_affine_branchForm _ _ _ _ (hp.ne (by decide))]
  have hC (w : ℂ) : E (MvPolynomial.C w) = Polynomial.C w := E.commutes w
  have h₀ : E (MvPolynomial.X 0) = Polynomial.C (l p+r p+y) + Polynomial.C u * Polynomial.X :=
    MvPolynomial.aeval_X _ _
  have h₁ : E (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ _
  change E _ = _
  simp only [map_add E, map_mul E, map_sub E, hC, h₀, h₁, κ, β, map_add, map_sub, map_mul, map_one]
  ring

private theorem symbolicResidual_map (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y u : ℂ) :
    (symbolicResidual p c s u).map (ev t y) =
      (affineNodeSlope (l p+r p+y) (gaussianQuarticPlaneResidual p c s t)).map (Polynomial.evalRingHom u) := by
  rw [← affineSlopeLineRestriction_eq_map_affineNodeSlope]
  let E := affineSlopeLineRestriction (l p+r p+y) u
  have hC (w : ℂ) : E (MvPolynomial.C w) = Polynomial.C w := E.commutes w
  have h (z : ℂ) : (symbolicBranchForm p u z).map (ev t y) =
      E (monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial z)) := by
    rw [← map_nodeSlope_branchForm p hp t y u z]
    exact (affineSlopeLineRestriction_eq_map_affineNodeSlope _ _ _).symm
  change _ = E (gaussianQuarticPlaneResidual p c s t)
  simp only [symbolicResidual, gaussianQuarticPlaneResidual, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_C, map_mul, ev_t, ev_cc, map_mul E, map_add E, map_prod E, hC, h]

private theorem divX_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (F : A[X]) :
    F.divX.map f = (F.map f).divX := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_map, Polynomial.coeff_divX]

/-- A residual branch factor after specializing the plane and slope. -/
def gaussianQuarticScalarBranch (p : IncidenceIndex → ℂ) (t y u z : ℂ) : ℂ[X] :=
  Polynomial.C (β p z*(z-y)) + Polynomial.C (κ p t z - β p z*u)*Polynomial.X

theorem gaussianQuarticScalarBranch_eq (p : IncidenceIndex → ℂ) (t y u z : ℂ) :
    gaussianQuarticScalarBranch p t y u z = Polynomial.C (β p z*(z-y)) +
      Polynomial.C (1 + ((z-l p)/(r p-l p))*(t-1) - β p z*u)*Polynomial.X := by
  unfold gaussianQuarticScalarBranch
  congr 3
  simp only [κ,div_eq_mul_inv]
  ring

/-- The conic equation in the scalar slope chart, written as products
of the six residual branch factors. -/
theorem gaussianQuarticConic_map_eq_branchProducts (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s t y u : ℂ) :
    (gaussianQuarticConicPolynomial p c s t y).map (Polynomial.evalRingHom u) =
      (Polynomial.C (c^2*s) * (∏ i ∈ lastThree, gaussianQuarticScalarBranch p t y u (p (.inl i))) +
      Polynomial.C ((s-1)*t) * ∏ i ∈ lastThree, gaussianQuarticScalarBranch p t y u (p (.inr i))).divX := by
  change ((affineNodeSlope (l p+r p+y) (gaussianQuarticPlaneResidual p c s t)).divX).map _ = _
  rw [divX_map, ← symbolicResidual_map p hp c s t y u]
  simp only [symbolicResidual, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_C, ev_cc, ev_t, map_mul, symbolicBranchForm_map, gaussianQuarticScalarBranch]

/-- Evaluation of the polynomial discriminant agrees with that of the
actual normalized conic. -/
theorem gaussianQuarticConic_discriminant_specialization
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s t y u : ℂ) :
    ev t y (quadraticCoefficientDiscriminant (symbolicResidual p c s u).divX) =
      (quadraticCoefficientDiscriminant (gaussianQuarticConicPolynomial p c s t y)).eval u := by
  have h := congrArg Polynomial.divX (symbolicResidual_map p hp c s t y u)
  rw [← divX_map, ← divX_map] at h
  change (symbolicResidual p c s u).divX.map (ev t y) =
    (gaussianQuarticConicPolynomial p c s t y).map (Polynomial.evalRingHom u) at h
  have hDisc := congrArg quadraticCoefficientDiscriminant h
  change _ = Polynomial.evalRingHom u _
  simpa only [quadraticCoefficientDiscriminant, Polynomial.coeff_map, map_pow, map_sub,
    map_mul, map_ofNat] using hDisc

#print axioms gaussianQuarticConic_discriminant_specialization

private abbrev leftNode (p : IncidenceIndex → ℂ) (i : Fin 3) := p (.inl i.succ)
private abbrev refWeight (p : IncidenceIndex → ℂ) (i : Fin 3) := β p (leftNode p i)
private abbrev refSlope (p : IncidenceIndex → ℂ) (i : Fin 3) := κ p 0 (leftNode p i)
private abbrev restrictOuter (t : ℂ) (F : TY) := F.map (Polynomial.evalRingHom t)

private theorem refWeight_ne_zero (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Fin 3) :
    refWeight p i ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hp.ne (by simp))) (sub_ne_zero.mpr (hp.ne (by simp)))

private theorem prod_lastThree_eq_prod_succ {M : Type*} [CommMonoid M] (f : Fin 4 → M) :
    (∏ i ∈ lastThree, f i) = ∏ j : Fin 3, f j.succ := by
  rw [show lastThree = ({1, 2, 3} : Finset (Fin 4)) from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Fin.prod_univ_three]
  rw [mul_assoc]
  rfl

private theorem symbolicResidual_reference (p : IncidenceIndex → ℂ) (c s u y : ℂ) :
    (symbolicResidual p c s u).map (ev 0 y) =
      referenceResidualCubic (c^2*s) (leftNode p) (refWeight p) (refSlope p) u y := by
  simp only [symbolicResidual, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod, map_mul, ev_cc, ev_t, mul_zero, Polynomial.C_0, zero_mul, add_zero,
    symbolicBranchForm_map, prod_lastThree_eq_prod_succ, referenceResidualCubic]

private def referenceLine (p : IncidenceIndex → ℂ) (c s : ℂ) : ℂ[X] :=
  Polynomial.C (c^2*s) * ∏ i : Fin 3,
    Polynomial.C (refWeight p i) * (Polynomial.C (leftNode p i) - Polynomial.X)

private theorem restrictOuter_symbolicResidual_coeff_zero (p : IncidenceIndex → ℂ) (c s u : ℂ) :
    restrictOuter 0 ((symbolicResidual p c s u).coeff 0) = referenceLine p c s := by
  apply Polynomial.funext
  intro y
  change ev 0 y ((symbolicResidual p c s u).coeff 0) = _
  rw [← Polynomial.coeff_map, symbolicResidual_reference, Polynomial.coeff_zero_eq_eval_zero]
  simp only [referenceResidualCubic, referenceLine, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, mul_zero, add_zero]

private theorem referenceLine_natDegree (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ)
    (hcs : c^2*s ≠ 0) : (referenceLine p c s).natDegree = 3 := by
  let f (i : Fin 3) :=
    Polynomial.C (refWeight p i) * (Polynomial.C (leftNode p i) - Polynomial.X)
  have hf (i : Fin 3) : (f i).natDegree = 1 := by
    dsimp only [f]
    rw [Polynomial.natDegree_C_mul (refWeight_ne_zero p hp i), ← neg_sub, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_sub_C]
  have hf₀ (i : Fin 3) : f i ≠ 0 := fun he => by simpa [he] using hf i
  change (Polynomial.C (c^2*s) * ∏ i, f i).natDegree = 3
  rw [Polynomial.natDegree_C_mul hcs, Polynomial.natDegree_prod _ _ (fun i _ => hf₀ i)]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem symbolicResidual_coeff_zero_natDegree_le (p : IncidenceIndex → ℂ) (c s u : ℂ) :
    ((symbolicResidual p c s u).coeff 0).natDegree ≤ 3 := by
  let f (b : Fin 4 → IncidenceIndex) (i : Fin 4) :=
    cc (β p (p (b i))) * (cc (p (b i)) - Y)
  have hf (b : Fin 4 → IncidenceIndex) (i : Fin 4) : (f b i).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp [cc]) Polynomial.natDegree_X_le)
  have hProd (b : Fin 4 → IncidenceIndex) : (∏ i ∈ lastThree, f b i).natDegree ≤ 3 := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ i ∈ lastThree, 1 := Finset.sum_le_sum fun i _ => hf b i
      _ = 3 := by decide
  have he : (symbolicResidual p c s u).coeff 0 =
      cc (c^2*s) * (∏ i ∈ lastThree, f Sum.inl i) + (cc (s-1)*T) * (∏ i ∈ lastThree, f Sum.inr i) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [symbolicResidual, symbolicBranchForm, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, f]
  rw [he, show cc (s-1)*T = Polynomial.C (Polynomial.C (s-1)*Polynomial.X) by rw [← Polynomial.C_mul]]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inl))
    ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inr)))

private theorem referenceLine_root (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s y : ℂ)
    (hcs : c^2*s ≠ 0) (hy : (referenceLine p c s).eval y = 0) :
    ∃ i : Fin 3, y = leftNode p i := by
  simp only [referenceLine, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X] at hy
  have hprod := (mul_eq_zero.mp hy).resolve_left hcs
  obtain ⟨i, _, h⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨i, (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (refWeight_ne_zero p hp i))).symm⟩

private theorem symbolicResidual_discriminant_reference (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s : ℂ) (hcs : c^2*s ≠ 0) :
    ∃ u : ℂ, ∀ y : ℂ, (referenceLine p c s).eval y = 0 →
      ev 0 y (quadraticCoefficientDiscriminant (symbolicResidual p c s u).divX) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_referenceSlope_nonzeroDiscriminants (c^2*s) hcs (leftNode p) (refWeight p)
    (refSlope p) (hp.comp (Sum.inl_injective.comp (Fin.succ_injective 3))) (refWeight_ne_zero p hp)
  refine ⟨u, ?_⟩
  intro y hy
  obtain ⟨i, rfl⟩ := referenceLine_root p hp c s y hcs hy
  have h := congrArg (fun Q : ℂ[X] => quadraticCoefficientDiscriminant Q.divX)
    (symbolicResidual_reference p c s u (leftNode p i))
  rw [← divX_map] at h
  have hDisc : ev 0 (leftNode p i) (quadraticCoefficientDiscriminant (symbolicResidual p c s u).divX) =
      quadraticCoefficientDiscriminant
        (referenceResidualCubic (c^2*s) (leftNode p) (refWeight p) (refSlope p) u (leftNode p i)).divX := by
    simpa only [quadraticCoefficientDiscriminant, Polynomial.coeff_map, map_sub, map_mul, map_pow, map_ofNat]
      using h
  rw [hDisc]
  exact hu i

#print axioms symbolicResidual_discriminant_reference

private theorem symbolicResidual_coeff_zero_eval (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y u : ℂ) :
    (restrictOuter t ((symbolicResidual p c s u).coeff 0)).eval y =
      MvPolynomial.eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) := by
  change ev t y ((symbolicResidual p c s u).coeff 0) = _
  rw [← Polynomial.coeff_map, symbolicResidual_map p hp, Polynomial.coeff_map,
    affineNodeSlope_coeff_zero]
  exact Polynomial.eval_C

/-- For a cofinite set of planes through the branch line there is a
transverse branch node whose conic over the field of slopes has
nonzero discriminant. -/
theorem gaussianQuarticConic_cofinite_nonzeroDiscriminant
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ} (hc : c ≠ 0)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad, ∃ y : ℂ,
      MvPolynomial.eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0 ∧
        quadraticCoefficientDiscriminant (gaussianQuarticConicPolynomial p c s t y) ≠ 0 := by
  have hcs : c^2*s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hs
  obtain ⟨u, hu⟩ := symbolicResidual_discriminant_reference p hp c s hcs
  let F := (symbolicResidual p c s u).coeff 0
  let D := quadraticCoefficientDiscriminant (symbolicResidual p c s u).divX
  have hRef : restrictOuter 0 F = referenceLine p c s :=
    restrictOuter_symbolicResidual_coeff_zero p c s u
  have hDeg : (restrictOuter 0 F).natDegree = 3 := by
    rw [hRef]
    exact referenceLine_natDegree p hp c s hcs
  have hF : F.natDegree = 3 := by
    apply le_antisymm (symbolicResidual_coeff_zero_natDegree_le p c s u)
    rw [← hDeg]
    exact Polynomial.natDegree_map_le
  have hLead : F.leadingCoeff.eval 0 ≠ 0 := by
    have hNz : restrictOuter 0 F ≠ 0 := by
      intro hz
      simp [hz] at hDeg
    have h := Polynomial.leadingCoeff_ne_zero.mpr hNz
    rwa [← Polynomial.coeff_natDegree, hDeg, Polynomial.coeff_map, ← hF, Polynomial.coeff_natDegree] at h
  have hSep (y : ℂ) (hy : (restrictOuter 0 F).eval y = 0) : (restrictOuter 0 D).eval y ≠ 0 := by
    rw [hRef] at hy
    exact hu y hy
  obtain ⟨bad₁, hf₁, h₁⟩ := polynomialFibres_cofinite_noCommonRoot F D 0 hLead hSep
  obtain ⟨bad₂, hf₂, h₂⟩ := gaussianQuarticPlaneResidual_cofinite_transverse_branchLine p hp hc hs hs₁
  refine ⟨bad₁ ∪ bad₂, hf₁.union hf₂, ?_⟩
  intro t ht
  have ht₁ : t ∉ bad₁ := fun h => ht (Or.inl h)
  have ht₂ : t ∉ bad₂ := fun h => ht (Or.inr h)
  obtain ⟨y, hy, _⟩ := h₂ t ht₂
  have hy' : (restrictOuter t F).eval y = 0 :=
    (symbolicResidual_coeff_zero_eval p hp c s t y u).trans hy
  have hD := (h₁ t ht₁).2 y hy'
  have hEvaluation := gaussianQuarticConic_discriminant_specialization p hp c s t y u
  refine ⟨y, hy, fun hzero => hD ?_⟩
  change ev t y D = 0
  rw [show ev t y D = (quadraticCoefficientDiscriminant (gaussianQuarticConicPolynomial p c s t y)).eval u
    from hEvaluation, hzero, Polynomial.eval_zero]

#print axioms gaussianQuarticConic_cofinite_nonzeroDiscriminant

end
end MumfordUpstream.GaussianWeierstrassScheme

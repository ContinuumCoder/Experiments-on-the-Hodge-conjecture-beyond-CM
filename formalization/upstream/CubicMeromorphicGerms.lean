import MumfordUpstream.CubicAnalyticJets
import OAI.Geometry.ComplexTorus.RiemannProjectivity.HolomorphicContourF

/-! # Simple and double poles in the analytic local ring

Coordinate differentiation acts on the actual holomorphic germs. At a
singular hypersurface point, the numerator obtained by differentiating
a simple pole has value zero. This is the differential contribution to
the paper's calculation of the first Hodge ideal.
-/

namespace MumfordUpstream.CubicAnalyticJets

open Filter Set
open scoped Topology
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.Geometry.ComplexTorus.RiemannProjectivity.HolomorphicContourF.Constructions.HolomorphicDerivative

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def derivativeFunction {n : ℕ} (i : Fin n) (f : Coordinates n → ℂ) (x : Coordinates n) : ℂ :=
  fderiv ℂ f x (Pi.single i 1)

private def derivativeOfGerm {n : ℕ} (i : Fin n) :
    Germ (𝓝 (0 : Coordinates n)) ℂ → Germ (𝓝 (0 : Coordinates n)) ℂ :=
  Germ.map' (derivativeFunction i) (fun _ _ h => h.fderiv.mono fun _ e =>
    congrArg (fun D : Coordinates n →L[ℂ] ℂ => D (Pi.single i 1)) e)

private theorem derivativeFunction_differentiableOn {n : ℕ} (i : Fin n) {f : Coordinates n → ℂ}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (derivativeFunction i f) U := by
  have h := contDiffOn_infty_of_differentiableOn hU hf
  have hF := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp h).2
  have hE : Differentiable ℂ (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : Coordinates n)) :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : Coordinates n)).differentiable
  exact hE.comp_differentiableOn (hF.differentiableOn (by simp))

def derivativeGerm {n : ℕ} (i : Fin n) (a : OriginGerm n) : OriginGerm n :=
  ⟨derivativeOfGerm i a.val, by
    obtain ⟨f, hf, U, hU, hxU, hD⟩ := a.property
    exact ⟨derivativeFunction i f, (Germ.map'_coe ..).symm.trans (congrArg (derivativeOfGerm i) hf),
      U, hU, hxU, derivativeFunction_differentiableOn i hU hD⟩⟩

private theorem derivativeGerm_val_rep {n : ℕ} (i : Fin n) {a : OriginGerm n} {f : Coordinates n → ℂ}
    (hf : (f : Germ (𝓝 (0 : Coordinates n)) ℂ) = a.val) :
    (derivativeGerm i a).val = (derivativeFunction i f : Germ (𝓝 (0 : Coordinates n)) ℂ) := by
  change derivativeOfGerm i a.val = _
  rw [← hf]
  rfl

theorem value_derivativeGerm {n : ℕ} (i : Fin n) (a : OriginGerm n) :
    valueHom 0 (derivativeGerm i a) = coordinateDerivative i a := by
  obtain ⟨f, hf, -⟩ := a.property
  change Germ.value (derivativeGerm i a).val = _
  rw [derivativeGerm_val_rep i hf]
  unfold coordinateDerivative
  rw [← hf]
  rfl

theorem derivativeGerm_add {n : ℕ} (i : Fin n) (a b : OriginGerm n) :
    derivativeGerm i (a + b) = derivativeGerm i a + derivativeGerm i b := by
  obtain ⟨f, hf, U, hU, hxU, hD⟩ := a.property
  obtain ⟨g, hg, V, hV, hxV, hE⟩ := b.property
  have hab : ((f + g : Coordinates n → ℂ) : Germ (𝓝 (0 : Coordinates n)) ℂ) = (a + b).val :=
    (Germ.coe_add f g).trans (congrArg₂ (· + ·) hf hg)
  apply Subtype.ext
  change (derivativeGerm i (a + b)).val = (derivativeGerm i a).val + (derivativeGerm i b).val
  rw [derivativeGerm_val_rep i hab, derivativeGerm_val_rep i hf, derivativeGerm_val_rep i hg, ← Germ.coe_add]
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with x hx hy
  exact congrArg (fun L : Coordinates n →L[ℂ] ℂ => L (Pi.single i 1))
    (fderiv_add (hD.differentiableAt (hU.mem_nhds hx)) (hE.differentiableAt (hV.mem_nhds hy)))

theorem derivativeGerm_mul {n : ℕ} (i : Fin n) (a b : OriginGerm n) :
    derivativeGerm i (a * b) = a * derivativeGerm i b + b * derivativeGerm i a := by
  obtain ⟨f, hf, U, hU, hxU, hD⟩ := a.property
  obtain ⟨g, hg, V, hV, hxV, hE⟩ := b.property
  have hab : ((f * g : Coordinates n → ℂ) : Germ (𝓝 (0 : Coordinates n)) ℂ) = (a * b).val :=
    (Germ.coe_mul f g).trans (congrArg₂ (· * ·) hf hg)
  apply Subtype.ext
  change (derivativeGerm i (a * b)).val = a.val * (derivativeGerm i b).val + b.val * (derivativeGerm i a).val
  rw [derivativeGerm_val_rep i hab, derivativeGerm_val_rep i hf, derivativeGerm_val_rep i hg, ← hf, ← hg,
    ← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_add]
  apply Germ.coe_eq.mpr
  filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with x hx hy
  exact congrArg (fun L : Coordinates n →L[ℂ] ℂ => L (Pi.single i 1))
    (fderiv_mul (hD.differentiableAt (hU.mem_nhds hx)) (hE.differentiableAt (hV.mem_nhds hy)))

@[simp] theorem derivativeGerm_const {n : ℕ} (i : Fin n) (c : ℂ) :
    derivativeGerm i (algebraMap ℂ (OriginGerm n) c) = 0 := by
  apply Subtype.ext
  rw [derivativeGerm_val_rep i (f := fun _ => c) rfl]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => by simp [derivativeFunction, fderiv_const_apply]

def analyticCoordinateDerivation {n : ℕ} (i : Fin n) : Derivation ℂ (OriginGerm n) (OriginGerm n) :=
  Derivation.mk'
    { toFun := derivativeGerm i
      map_add' := derivativeGerm_add i
      map_smul' := by
        intro c a
        rw [Algebra.smul_def, derivativeGerm_mul, derivativeGerm_const, mul_zero, add_zero]
        rfl }
    (fun a b => by
      change derivativeGerm i (a * b) = a * derivativeGerm i b + b * derivativeGerm i a
      exact derivativeGerm_mul i a b)

@[simp] theorem derivativeGerm_coordinate {n : ℕ} (i j : Fin n) :
    derivativeGerm i (coordinate n j) = if i = j then 1 else 0 := by
  let L : Coordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj j
  apply Subtype.ext
  rw [derivativeGerm_val_rep i (f := L) rfl]
  by_cases h : i = j
  · subst j
    have h : (if i = i then (1 : OriginGerm n) else 0) = 1 := by simp
    rw [h]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by simp [derivativeFunction, L]
  · simp only [ite_eq_right h]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by simp [derivativeFunction, L, Pi.single_eq_of_ne (Ne.symm h)]

/-- Analytic differentiation of the polynomial germ agrees with polynomial differentiation
as a germ, including away from its center. -/
theorem derivativeGerm_polynomial {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    derivativeGerm i (polynomialGerm n p) = polynomialGerm n (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polynomialGerm]
  | add p q hp hq => simp [derivativeGerm_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, derivativeGerm_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        show polynomialGerm n (MvPolynomial.X j) = coordinate n j from MvPolynomial.aeval_X _ _,
        derivativeGerm_coordinate]
      by_cases h : i = j
      · subst j
        simp [mul_comm, add_comm]
      · simp [h, mul_comm, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

/-- For a hypersurface equation with vanishing value and linear terms,
the numerator of a differentiated simple pole belongs to the maximal ideal. -/
theorem differentialNumerator_mem_maximalIdeal {n : ℕ} (i : Fin n) (f a : OriginGerm n)
    (h₀ : valueHom 0 f = 0) (h₁ : coordinateDerivative i f = 0) :
    f * derivativeGerm i a - derivativeGerm i f * a ∈ IsLocalRing.maximalIdeal (OriginGerm n) := by
  rw [← originIdeal_eq_maximalIdeal, mem_originIdeal]
  simp only [map_sub, map_mul, value_derivativeGerm, h₀, h₁, zero_mul, sub_self]

#print axioms analyticCoordinateDerivation
#print axioms differentialNumerator_mem_maximalIdeal

end

end MumfordUpstream.CubicAnalyticJets

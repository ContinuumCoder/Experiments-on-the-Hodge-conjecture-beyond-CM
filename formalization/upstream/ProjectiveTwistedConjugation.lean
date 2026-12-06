import MumfordUpstream.ProjectiveTwistedGreenPrimitive
import OAI.Analysis.HodgeTheory.Decomposition.Dolbeault

/-! The twisted differential is conjugate to the ordinary exterior
differential by the quarter-turn on the pure components. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Projectors.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Dolbeault.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicTypes.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (X : SmoothProjectivePresentation)

private def phase {n : ℕ} (i : Bidegree n) : ℂ := Complex.I ^ i.val.1 * (-Complex.I) ^ i.val.2

private theorem phase_ne_zero {n : ℕ} (i : Bidegree n) : phase i ≠ 0 := by
  simp [phase,Complex.I_ne_zero]

private def diagonalOperator (n : ℕ) (a : Bidegree n → ℂ) : Module.End ℂ (X.componentForms n) :=
  ∑ i, a i • componentProjection X n i

private theorem diagonalOperator_on_pure (n : ℕ) (a : Bidegree n → ℂ)
    (i : Bidegree n) (h : X.componentForms n) (hh : h ∈ pureFormsAt X n i) :
    diagonalOperator X n a h = a i • h := by
  simp only [diagonalOperator,LinearMap.sum_apply,LinearMap.smul_apply,
    componentProjection_on_pure X n _ i h hh]
  simp

private theorem diagonalOperator_inverse (n : ℕ) (a : Bidegree n → ℂ) (ha : ∀ i, a i ≠ 0)
    (f : X.componentForms n) :
    diagonalOperator X n (fun i => (a i)⁻¹) (diagonalOperator X n a f) = f := by
  calc
    _ = ∑ i, diagonalOperator X n (fun i => (a i)⁻¹)
        (a i • componentProjection X n i f) := by
          have hSum : diagonalOperator X n a f = ∑ i, a i • componentProjection X n i f := by simp [diagonalOperator]
          rw [hSum, map_sum]
    _ = ∑ i, componentProjection X n i f := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul,diagonalOperator_on_pure X n _ i _ (componentProjection_pure X n i f),
            smul_smul,mul_inv_cancel₀ (ha i),one_smul]
    _ = f := sum_componentProjection X n f

def componentQuarterTurn (n : ℕ) : X.componentForms n ≃ₗ[ℂ] X.componentForms n :=
  { diagonalOperator X n phase with
    invFun := diagonalOperator X n (fun i => (phase i)⁻¹)
    left_inv := diagonalOperator_inverse X n phase phase_ne_zero
    right_inv := fun f => by
      change diagonalOperator X n phase (diagonalOperator X n (fun i => (phase i)⁻¹) f) = f
      have h := diagonalOperator_inverse X n (fun i => (phase i)⁻¹)
        (fun i => inv_ne_zero (phase_ne_zero i)) f
      simpa only [inv_inv] using h }

theorem componentTwistedDerivative_quarterTurn (n : ℕ) (f : X.componentForms n) :
    componentTwistedDerivative X n (componentQuarterTurn X n f) =
      componentQuarterTurn X (n+1) (X.componentExteriorDerivative n f) := by
  have hPure (i : Bidegree n) (u : X.componentForms n) (hu : u ∈ pureFormsAt X n i) :
      componentTwistedDerivative X n (componentQuarterTurn X n u) =
        componentQuarterTurn X (n+1) (X.componentExteriorDerivative n u) := by
    obtain ⟨a,b,ha,hb,hd⟩ := derivative_pure_decomposition n i u hu
    have hPlus : phase (advanceHolomorphic i) = phase i * Complex.I := by
      dsimp [phase,advanceHolomorphic]
      rw [pow_succ]
      ring
    have hMinus : phase (advanceAntiholomorphic i) = phase i * (-Complex.I) := by
      simp [phase,advanceAntiholomorphic,pow_succ,mul_assoc]
    have H : typeRotationEigenvalue (advanceHolomorphic i) =
        typeRotationEigenvalue i + Complex.I := by
      dsimp [typeRotationEigenvalue,advanceHolomorphic]
      push_cast
      ring
    have K : typeRotationEigenvalue (advanceAntiholomorphic i) =
        typeRotationEigenvalue i - Complex.I := by
      dsimp [typeRotationEigenvalue,advanceAntiholomorphic]
      push_cast
      ring
    change componentTwistedDerivative X n (diagonalOperator X n phase u) =
      diagonalOperator X (n+1) phase (X.componentExteriorDerivative n u)
    rw [diagonalOperator_on_pure X n _ i u hu,map_smul,hd,map_add,
      diagonalOperator_on_pure X (n+1) _ (advanceHolomorphic i) a ha,
      diagonalOperator_on_pure X (n+1) _ (advanceAntiholomorphic i) b hb,hPlus,hMinus]
    change phase i • (componentRotation X (n+1) (X.componentExteriorDerivative n u) -
      X.componentExteriorDerivative n (componentRotation X n u)) = _
    rw [componentRotation_pure X n i u hu,map_smul,hd,map_add,
      componentRotation_pure X (n+1) _ a ha,componentRotation_pure X (n+1) _ b hb,H,K]
    simp only [add_smul,sub_smul,neg_smul,mul_smul,smul_add,smul_sub]
    abel_nf
    simp only [neg_one_zsmul,smul_neg]
  rw [← sum_componentProjection X n f]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i _ => hPure i _ (componentProjection_pure X n i f))

theorem componentQuarterTurn_squared (n : ℕ) (f : X.componentForms n) :
    componentQuarterTurn X n (componentQuarterTurn X n f) = (-1 : ℂ)^n • f := by
  have hPure (i : Bidegree n) (u : X.componentForms n) (hu : u ∈ pureFormsAt X n i) :
      componentQuarterTurn X n (componentQuarterTurn X n u) = (-1 : ℂ)^n • u := by
    change diagonalOperator X n phase (diagonalOperator X n phase u) = _
    rw [diagonalOperator_on_pure X n _ i u hu, map_smul,
      diagonalOperator_on_pure X n _ i u hu, smul_smul]
    congr 1
    have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
    have hnegI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simpa using hI
    have hDegree : i.val.1 + i.val.2 = n := i.property
    calc
      phase i * phase i = (Complex.I ^ i.val.1 * Complex.I ^ i.val.1) *
          ((-Complex.I) ^ i.val.2 * (-Complex.I) ^ i.val.2) := by
            unfold phase
            ac_rfl
      _ = (-1 : ℂ)^n := by rw [← mul_pow, ← mul_pow, hI, hnegI, ← pow_add, hDegree]
  rw [← sum_componentProjection X n f]
  simp only [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => hPure i _ (componentProjection_pure X n i f))

theorem componentQuarterTurn_twistedDerivative (n : ℕ) (f : X.componentForms n) :
    componentQuarterTurn X (n+1) (componentTwistedDerivative X n f) =
      - X.componentExteriorDerivative n (componentQuarterTurn X n f) := by
  obtain ⟨g,rfl⟩ := (componentQuarterTurn X n).surjective f
  rw [componentTwistedDerivative_quarterTurn, componentQuarterTurn_squared,
    componentQuarterTurn_squared, map_smul, pow_succ, mul_neg_one, neg_smul]

theorem componentTwistedDerivative_exterior_anticommute (n : ℕ) (f : X.componentForms n) :
    componentTwistedDerivative X (n+1) (X.componentExteriorDerivative n f) =
      - X.componentExteriorDerivative (n+1) (componentTwistedDerivative X n f) := by
  change componentRotation X (n+1+1)
      (X.componentExteriorDerivative (n+1) (X.componentExteriorDerivative n f)) -
    X.componentExteriorDerivative (n+1)
      (componentRotation X (n+1) (X.componentExteriorDerivative n f)) =
    - X.componentExteriorDerivative (n+1)
      (componentRotation X (n+1) (X.componentExteriorDerivative n f) -
        X.componentExteriorDerivative n (componentRotation X n f))
  simp only [X.componentExteriorDerivative_squared, map_zero, zero_sub, map_sub, sub_zero]

theorem componentTwistedDerivative_squared (n : ℕ) (f : X.componentForms n) :
    componentTwistedDerivative X (n+1) (componentTwistedDerivative X n f) = 0 := by
  obtain ⟨g,rfl⟩ := (componentQuarterTurn X n).surjective f
  rw [componentTwistedDerivative_quarterTurn, componentTwistedDerivative_quarterTurn,
    X.componentExteriorDerivative_squared, map_zero]

variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

theorem componentQuarterTurn_laplacian (n : ℕ) (f : X.componentForms (n+1)) :
    componentQuarterTurn X (n+1) (componentPositiveLaplacian X n f) =
      componentPositiveLaplacian X n (componentQuarterTurn X (n+1) f) := by
  change diagonalOperator X (n+1) phase (componentPositiveLaplacian X n f) =
    componentPositiveLaplacian X n (diagonalOperator X (n+1) phase f)
  unfold diagonalOperator
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    componentPositiveLaplacian_projection]

/-- The `ddᶜ` lemma for closed, twisted-closed, Betti-exact smooth forms
of total degree at least two on a projective smooth complex scheme. -/
theorem exists_ddcPrimitive (n : ℕ) (f : X.componentClosedForms (n+1+1))
    (hf : X.closedFormBettiClass (n+1+1) f = 0)
    (hC : componentTwistedDerivative X (n+1+1) f.val = 0) :
    ∃ g : X.componentForms n,
      X.componentExteriorDerivative (n+1) (componentTwistedDerivative X n g) = f.val := by
  obtain ⟨ω,hωD,hωC,v,hv⟩ := exists_twistedClosedGreenPrimitive X n f hf hC
  let C := componentQuarterTurn X (n+1)
  let u := C.symm ω
  let z := C.symm v
  have hC_u : C u = ω := C.apply_symm_apply ω
  have hC_z : C z = v := C.apply_symm_apply v
  have hu : X.componentExteriorDerivative (n+1) u = 0 := by
    apply (componentQuarterTurn X (n+1+1)).injective
    rw [map_zero,← componentTwistedDerivative_quarterTurn X (n+1) u,
      show componentQuarterTurn X (n+1) u = ω from hC_u,hωC]
  have hL : componentPositiveLaplacian X n z = u := by
    apply C.injective
    rw [show C (componentPositiveLaplacian X n z) =
      componentPositiveLaplacian X n (C z) from componentQuarterTurn_laplacian X n z,hC_z,hC_u,hv]
  have hz : X.componentExteriorDerivative (n+1) z = 0 := by
    exact closed_of_laplacian_closed X n z (hL.symm ▸ hu)
  let w := componentCodifferential X n z
  have hw : X.componentExteriorDerivative n w = u := by
    change X.componentExteriorDerivative n w +
      componentCodifferential X (n+1) (X.componentExteriorDerivative (n+1) z) = u at hL
    rwa [hz,map_zero,add_zero] at hL
  refine ⟨componentQuarterTurn X n w,?_⟩
  rw [componentTwistedDerivative_quarterTurn X n w,hw]
  exact (congrArg (X.componentExteriorDerivative (n+1)) hC_u).trans hωD

#print axioms componentTwistedDerivative_quarterTurn
#print axioms componentQuarterTurn_squared
#print axioms componentQuarterTurn_twistedDerivative
#print axioms componentTwistedDerivative_exterior_anticommute
#print axioms componentTwistedDerivative_squared
#print axioms exists_ddcPrimitive

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential

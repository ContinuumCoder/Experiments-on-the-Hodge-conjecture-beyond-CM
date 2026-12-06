import Mumford.MumfordSevenGaussianGram
import MumfordUpstream.QuaternionAuxiliaryHermitianNorm

/-! The auxiliary trace Gram matrix for both scales of the conductor-seven period. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private abbrev b := CoverType.gaussian
private abbrev K := PrimitiveDeckField b
private abbrev θ := primitiveDeckImaginary b

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [IsScalarTower ℚ F E]
  [Algebra K ℂ] [IsScalarTower ℚ K ℂ] [Algebra K E] [IsScalarTower ℚ K E] [FiniteDimensional K E]

/-- Exchange the two trace weights and rescale the second coordinate. -/
private def traceWeightSwitch (u : E) (hu : u ≠ 0) : (E × E) ≃ₗ[K] (E × E) where
  toFun x := (x.2,u⁻¹*x.1)
  invFun y := (u*y.2,y.1)
  left_inv x := by
    change (u*(u⁻¹*x.1),x.2) = x
    exact Prod.ext (by rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul]) rfl
  right_inv y := by
    change (y.1,u⁻¹*(u*y.2)) = y
    exact Prod.ext rfl (by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul])
  map_add' x y := Prod.ext rfl (by simp [mul_add])
  map_smul' a x := Prod.ext rfl (by simp [Algebra.smul_def]; ring)

/-- In either period scale the marked auxiliary form has the same rational
trace matrix up to a nonzero rational factor. -/
theorem markedAuxiliaryHermitianGram_of_seventh_cubic_with_scale
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (ν : K) (hν : ν = θ ∨ ν = -θ) (t : F) (hScale : t = -1 ∨ t = μ)
    (hξ : m.ξ = algebraMap K E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E μ * m.ξ)) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ eA : Basis (Fin 6) K (E × E),
      markedAuxiliaryHermitianGram b m eA =
        algebraMap ℚ K d • (algebraMap ℚ K).mapMatrix Mumford.SevenGaussianGram.cubicTraceMatrix := by
  classical
  let k := algebraMap ℚ K
  let f : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let e₀ := extendedCubicBasis τ labels hLabels e hE
  have hμ₀ : μ ≠ 0 := by
    intro h
    rw [h] at hμ
    norm_num at hμ
  let J : (E × E) ≃ₗ[K] (E × E) :=
    if t = -1 then LinearEquiv.refl K _ else
      traceWeightSwitch (algebraMap F E μ) ((map_ne_zero (algebraMap F E)).mpr hμ₀)
  let eJ := (e₀.prod e₀).map J
  let eA := eJ.reindex f
  let A := markedAuxiliaryHermitianGram b m eA
  let C := k.mapMatrix Mumford.SevenGaussianGram.cubicTraceMatrix
  have hθ : θ * θ = -1 := by
    simpa only [pow_two,primitiveDeckImaginarySquare,map_neg,map_one] using primitiveDeckImaginary_sq b
  have hθNorm : -(2 * θ) * θ = 2 := by
    rw [neg_mul,mul_assoc,hθ,mul_neg_one,neg_neg]
  obtain ⟨d,hd,hNorm⟩ : ∃ d : ℚ, d ≠ 0 ∧ -(2 * θ) * ν = k d := by
    rcases hν with h | h
    · exact ⟨2,two_ne_zero,by rw [h,hθNorm]; exact (map_ofNat k 2).symm⟩
    · exact ⟨-2,neg_ne_zero.mpr two_ne_zero,by rw [h,mul_neg,hθNorm,map_neg,map_ofNat]⟩
  have hTrace := Mumford.SevenGaussianGram.binaryTraceMatrix_of_seventh_cubic μ e he hμ
  let ι := algebraMap F E
  let emb (x : F × F) : E × E := (ι x.1, ι x.2)
  have hEntry (x y : F × F) : markedAuxiliaryHermitian b m (J (emb x)) (J (emb y)) =
      k d * k (Algebra.trace ℚ F ((-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2)) := by
    by_cases ht : t = -1
    · have hJ : J = LinearEquiv.refl K (E × E) := ite_eq_left ht
      rw [hJ, LinearEquiv.refl_apply, LinearEquiv.refl_apply]
      have h := markedAuxiliaryHermitian_cubic_entries b τ labels hLabels m ν t μ hξ hη x y
      rw [ht] at h
      change markedAuxiliaryHermitian b m (emb x) (emb y) =
        (-(2 * θ) * ν) * k (Algebra.trace ℚ F ((-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2)) at h
      rwa [hNorm] at h
    · have htμ : t = μ := hScale.resolve_left ht
      have hJ : J = traceWeightSwitch (ι μ) ((map_ne_zero ι).mpr hμ₀) := ite_eq_right ht
      have hemb (v : F × F) : J (emb v) = emb (v.2,μ⁻¹*v.1) := by
        rw [hJ]
        change (ι v.2, (ι μ)⁻¹ * ι v.1) = (ι v.2,ι (μ⁻¹*v.1))
        rw [map_mul, map_inv₀]
      rw [hemb,hemb]
      have h := markedAuxiliaryHermitian_cubic_entries b τ labels hLabels m ν t μ hξ hη
        (x.2,μ⁻¹*x.1) (y.2,μ⁻¹*y.1)
      rw [htμ] at h
      change markedAuxiliaryHermitian b m (emb (x.2,μ⁻¹*x.1)) (emb (y.2,μ⁻¹*y.1)) =
        (-(2 * θ) * ν) * k (Algebra.trace ℚ F
          (μ*x.2*y.2 + (μ * -μ)*(μ⁻¹*x.1)*(μ⁻¹*y.1))) at h
      rw [hNorm] at h
      have hCoeff : μ*x.2*y.2 + (μ * -μ)*(μ⁻¹*x.1)*(μ⁻¹*y.1) =
          (-1) * x.1 * y.1 + (-(1 : F) * -μ) * x.2 * y.2 := by
        field_simp
        ring
      rwa [hCoeff] at h
  have hAJ : markedAuxiliaryHermitianGram b m eJ =
      k d • k.mapMatrix (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        Mumford.TraceNorm.weightedTraceMatrix,emb,ι,Basis.prod_apply,extendedCubicBasis_apply,mul_comm] using
        hEntry (e j,0) (e i,0)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        emb,ι,Basis.prod_apply,extendedCubicBasis_apply] using hEntry (0,e j) (e i,0)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        emb,ι,Basis.prod_apply,extendedCubicBasis_apply] using hEntry (e j,0) (0,e i)
    · simpa [eJ,e₀,markedAuxiliaryHermitianGram,Mumford.TraceNorm.binaryTraceMatrix,
        Mumford.TraceNorm.weightedTraceMatrix,emb,ι,Basis.prod_apply,extendedCubicBasis_apply,
        mul_assoc,mul_left_comm,mul_comm] using
        hEntry (0,e j) (0,e i)
  have hA : A = k d • C := by
    apply Matrix.ext
    intro i j
    have ha := congrArg (fun M => M (f.symm i) (f.symm j)) hAJ
    have ha' : A i j = k d * k ((Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) (f.symm i) (f.symm j)) := by
      simpa only [A,eA,markedAuxiliaryHermitianGram,Matrix.of_apply,Module.Basis.reindex_apply,
        Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,k] using ha
    have hb : (Mumford.TraceNorm.binaryTraceMatrix e (-1) μ) (f.symm i) (f.symm j) =
        Mumford.SevenGaussianGram.cubicTraceMatrix i j := congrArg (fun M => M i j) hTrace
    exact ha'.trans (congrArg (fun q => k d * k q) hb)
  exact ⟨d, hd, eA, hA⟩

#print axioms markedAuxiliaryHermitianGram_of_seventh_cubic_with_scale

end
end Mumford.QuaternionHodgeStructure

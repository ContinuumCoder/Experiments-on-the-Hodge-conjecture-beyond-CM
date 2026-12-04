import MumfordUpstream.MumfordNativeQuaternionGauge
import MumfordUpstream.WeightOneRealCoordinates
import MumfordUpstream.MumfordClassicalMarkedPeriod

/-! The marked real split line is determined by the actual Weil operator
on the original fourfold. -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open Mumford.BinaryPeriod Mumford.QuaternionTriple Mumford.HodgeCircle Mumford.AbelianPowerHodge
open Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.PowerTensorCoordinates (factorwiseAction factorwiseAction_mul factorwiseAction_repr)
open scoped Classical MatrixGroups TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
private abbrev zI := Units.mk0 Complex.I Complex.I_ne_zero

section WeightOne

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

theorem mem_holomorphic_iff_weil_i (H : WeightOneHodgeStructure U) (x : Complexification U) :
    x ∈ H.holomorphic ↔ weightOneAction H zI x = Complex.I • x := by
  constructor
  · intro hx
    simpa [zI, SignSwitch.CM.signValue] using weightOneAction_of_type H zI true x hx
  · intro hx
    have hx' : x ∈ H.holomorphic ⊔ H.antiholomorphic := by rw [H.complementary.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    have he₁ : weightOneAction H zI u = Complex.I • u := by
      simpa [zI, SignSwitch.CM.signValue] using weightOneAction_of_type H zI true u hu
    have he₂ : weightOneAction H zI v = -Complex.I • v := by
      simpa [zI, SignSwitch.CM.signValue] using weightOneAction_of_type H zI false v hv
    rw [map_add, he₁, he₂, smul_add] at hx
    have hz : (-Complex.I - Complex.I) • v = 0 := by rw [sub_smul, add_left_cancel hx, sub_self]
    have hne : -Complex.I - Complex.I ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      norm_num at h'
    simpa [(smul_eq_zero.mp hz).resolve_left hne] using hu

theorem mem_antiholomorphic_iff_weil_i (H : WeightOneHodgeStructure U) (x : Complexification U) :
    x ∈ H.antiholomorphic ↔ weightOneAction H zI x = -Complex.I • x := by
  constructor
  · intro hx
    simpa [zI, SignSwitch.CM.signValue] using weightOneAction_of_type H zI false x hx
  · intro hx
    have hx' : x ∈ H.holomorphic ⊔ H.antiholomorphic := by rw [H.complementary.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    have he₁ : weightOneAction H zI u = Complex.I • u := (mem_holomorphic_iff_weil_i H u).mp hu
    have he₂ : weightOneAction H zI v = -Complex.I • v := by
      simpa [zI, SignSwitch.CM.signValue] using weightOneAction_of_type H zI false v hv
    rw [map_add, he₁, he₂, smul_add] at hx
    have hz : (Complex.I - (-Complex.I)) • u = 0 := by rw [sub_smul, add_right_cancel hx, sub_self]
    have hne : Complex.I - (-Complex.I) ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      norm_num at h'
    simpa [(smul_eq_zero.mp hz).resolve_left hne] using hv

private theorem coeff_conjugate_eq (v : Complexification U) :
    scalarConjugate ℚ ℂ U conj v = coefficientConjugation U v := by
  induction v using TensorProduct.inductionOn with
  | tmul c x => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

private theorem weightOneAction_i_conjugation (H : WeightOneHodgeStructure U) (v : Complexification U) :
    scalarConjugate ℚ ℂ U conj (weightOneAction H zI v) =
      weightOneAction H zI (scalarConjugate ℚ ℂ U conj v) := by
  simp only [coeff_conjugate_eq]
  have hv : v ∈ H.holomorphic ⊔ H.antiholomorphic := by rw [H.complementary.sup_eq_top]; trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  have hx' := (H.conjugate_mem x).mpr hx
  have hy' := (H.conjugate_mem (coefficientConjugation U y)).mp (by rwa [coefficientConjugation_involutive])
  simp only [map_add]
  congr 1
  · rw [weightOneAction_of_type H zI true x hx, coefficientConjugation_smul,
      weightOneAction_of_type H zI false _ hx']
    simp [zI, SignSwitch.CM.signValue]
  · rw [weightOneAction_of_type H zI false y hy, coefficientConjugation_smul,
      weightOneAction_of_type H zI true _ hy']
    simp [zI, SignSwitch.CM.signValue]

private theorem weightOneAction_i_square (H : WeightOneHodgeStructure U) (v : Complexification U) :
    weightOneAction H zI (weightOneAction H zI v) = -v := by
  have hv : v ∈ H.holomorphic ⊔ H.antiholomorphic := by rw [H.complementary.sup_eq_top]; trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  simp only [map_add, neg_add]
  congr 1
  · rw [weightOneAction_of_type H zI true x hx, map_smul, weightOneAction_of_type H zI true x hx, smul_smul]
    simp [zI, SignSwitch.CM.signValue]
  · rw [weightOneAction_of_type H zI false y hy, map_smul, weightOneAction_of_type H zI false y hy, smul_smul]
    simp [zI, SignSwitch.CM.signValue]

private theorem one_factor_injective (d : Basis Word ℂ (Complexification U)) (active : Fin 3) :
    Function.Injective (fun W : M₂ => factorwiseAction (singleWordBasis d) (oneFactorMatrix active W)) := by
  intro P Q h
  ext i j
  let w : Word := fun _ => j
  have hm := congrArg (fun S : End ℂ (Complexification U) => d.repr (S (d w)) (Function.update w active i)) h
  simpa only [oneFactorMatrix_basis_coordinate, w] using hm

private theorem active_weil_square (H : WeightOneHodgeStructure U) (d : Basis Word ℂ (Complexification U))
    (active : Fin 3) (W : M₂)
    (hW : weightOneAction H zI = factorwiseAction (singleWordBasis d) (oneFactorMatrix active W)) : W * W = -1 := by
  have hComp : (fun j => oneFactorMatrix active W j * oneFactorMatrix active W j) =
      oneFactorMatrix active (W * W) := by
    funext j
    by_cases h : active = j <;> simp [oneFactorMatrix, h]
  ext i j
  let w : Word := fun _ => j
  have hv := weightOneAction_i_square H (d w)
  rw [hW, ← LinearMap.comp_apply, ← factorwiseAction_mul, hComp] at hv
  have he := congrArg (fun v => d.repr v (Function.update w active i)) hv
  rw [oneFactorMatrix_basis_coordinate, map_neg, Finsupp.neg_apply, Basis.repr_self, Finsupp.single_apply] at he
  by_cases h : i = j
  · subst i
    have hw : Function.update w active j = w := by simp [w]
    simpa [hw, Matrix.one_apply] using he
  · have hw : w ≠ Function.update w active i := fun hk => (Ne.symm h) (by simpa [w] using congrFun hk active)
    simpa [hw, Matrix.one_apply, h] using he

/-- Reality of the Weil action at `i` forces the active matrix to
intertwine the two conjugate quaternion coordinates. -/
private theorem active_weil_quaternion_commute
    (H : WeightOneHodgeStructure U) (d : Basis Word ℂ (Complexification U)) (active : Fin 3) (W : M₂)
    (hW : weightOneAction H zI = factorwiseAction (singleWordBasis d) (oneFactorMatrix active W))
    (B : Fin 3 → ℂ) (hB : ∀ i, B i ≠ 0) (n : ℂ)
    (hConj : ∀ v, d.equivFun (scalarConjugate ℚ ℂ U conj v) =
       n⁻¹ • Mumford.QuaternionMatrixDescent.quadraticOperator conj.toRingEquiv B (d.equivFun v)) :
    W * QuaternionSplit.secondGenerator (B active) = QuaternionSplit.secondGenerator (B active) * W.map conj := by
  let G (i : Fin 3) := secondGeneratorUnit (B i) (hB i)
  have hCoord (v : Complexification U) :
      d.equivFun (scalarConjugate ℚ ℂ U conj v) =
        n⁻¹ • coordinateCoefficientTransport conj.toRingEquiv (Equiv.refl (Fin 3)) G (d.equivFun v) := by
    have hId (x : Word) : x ∘ ⇑(Equiv.refl (Fin 3)) = x := rfl
    simpa only [coordinateCoefficientTransport, Mumford.QuaternionMatrixDescent.quadraticOperator, G,
      secondGeneratorUnit_coe, reorder, Equiv.refl_symm, hId] using hConj v
  have hEq : factorCoefficientTransport conj.toRingEquiv (G active) W = W := by
    apply one_factor_injective d active
    apply LinearMap.ext
    intro v
    let u := coefficientConjugation U v
    have hcv : scalarConjugate ℚ ℂ U conj u = v := by rw [coeff_conjugate_eq, coefficientConjugation_involutive]
    have h := individual_factor_transport_of_quaternion_gauge d conj (Equiv.refl (Fin 3)) G n⁻¹ hCoord active W u
    have hr := weightOneAction_i_conjugation H u
    rw [hW, hcv] at hr
    simpa only [Equiv.refl_apply, hcv, hr] using h.symm
  change W * QuaternionSplit.secondGenerator (B active) = QuaternionSplit.secondGenerator (B active) * W.map conj.toRingEquiv
  simpa only [hEq, G, secondGeneratorUnit_coe] using factorCoefficientTransport_mul_unit conj.toRingEquiv (G active) W

end WeightOne

private theorem conjugate_column_opposite_eigenvalue (M Q : M₂) (v : Fin 2 → ℂ)
    (hR : M * Q = Q * M.map conj) (hv : M.mulVec v = Complex.I • v) :
    M.mulVec (Q.mulVec (fun j => conj (v j))) = -Complex.I • Q.mulVec (fun j => conj (v j)) := by
  rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec]
  have hc : (M.map conj).mulVec (fun j => conj (v j)) = -Complex.I • (fun j => conj (v j)) := by
    funext j
    have he := congrArg (fun u : Fin 2 → ℂ => conj (u j)) hv
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, smul_eq_mul] using he
  rw [hc, Matrix.mulVec_smul]

private theorem metric_of_conjugate_column (r : ℝ) (v : Fin 2 → ℂ) :
    let Q := QuaternionSplit.secondGenerator (r : ℂ)
    let C : M₂ := Matrix.of fun i j => (![v, Q.mulVec (fun k => conj (v k))] : Fin 2 → Fin 2 → ℂ) j i
    C.det = (metric 1 (-r) (v 0, v 1) : ℂ) := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuaternionSplit.secondGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zero_mul, one_mul,
    Matrix.cons_val_fin_one, zero_add, add_zero]
  change v 0 * star (v 0) - (r : ℂ) * star (v 1) * v 1 = (metric 1 (-r) (v 0, v 1) : ℂ)
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, metric] <;> ring

/-- An active real Weil matrix yields a nonisotropic holomorphic line.
The determinant of an eigenvector and its quaternion conjugate is the
self-pairing in `⟨1,-r⟩`. -/
theorem exists_nonisotropic_split_eigenline_of_weil
    {U : Type*} [AddCommGroup U] [Module ℚ U]
    (H : WeightOneHodgeStructure U) (d : Basis Word ℂ (Complexification U)) (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction H zI = factorwiseAction (singleWordBasis d) (oneFactorMatrix active W.val))
    (B : Fin 3 → ℂ) (hB : ∀ i, B i ≠ 0) (r : ℝ) (hr : B active = (r : ℂ)) (n : ℂ)
    (hConj : ∀ v, d.equivFun (scalarConjugate ℚ ℂ U conj v) =
      n⁻¹ • Mumford.QuaternionMatrixDescent.quadraticOperator conj.toRingEquiv B (d.equivFun v)) :
    ∃ v : Fin 2 → ℂ, W.val.mulVec v = Complex.I • v ∧ metric 1 (-r) (v 0, v 1) ≠ 0 := by
  let M := W.val
  let Q := QuaternionSplit.secondGenerator (r : ℂ)
  have hm : M.det = 1 := W.property
  have hs : M * M = -1 := active_weil_square H d active M hW
  have hR : M * Q = Q * M.map conj := by
    simpa only [M, Q, hr] using active_weil_quaternion_commute H d active W.val hW B hB n hConj
  have hCH : M * M + M.det • (1 : M₂) = M.trace • M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two] <;> ring
  rw [hs, hm, one_smul, neg_add_cancel] at hCH
  have hM : M ≠ 0 := fun h => by rw [h, Matrix.det_zero] at hm; exact zero_ne_one hm
  have hTr : M.trace = 0 := (smul_eq_zero.mp hCH.symm).resolve_right hM
  let f : End ℂ (Fin 2 → ℂ) := M.toLin'
  have hE : f.HasEigenvalue Complex.I := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    change Polynomial.IsRoot M.toLin'.charpoly Complex.I
    rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two, hTr, hm]
    simp [Polynomial.IsRoot, Complex.I_sq]
  obtain ⟨v, hv⟩ := hE.exists_hasEigenvector
  have hv' : M.mulVec v = Complex.I • v := hv.apply_eq_smul
  let cv (j : Fin 2) := conj (v j)
  let w := Q.mulVec cv
  have hw : M.mulVec w = -Complex.I • w := conjugate_column_opposite_eigenvalue M Q v hR hv'
  have hq : r ≠ 0 := fun h => hB active (by simp [hr, h])
  have hw₀ : w ≠ 0 := by
    intro hz
    apply hv.2
    have h₀ := congrFun hz (0 : Fin 2)
    have h₁ := congrFun hz (1 : Fin 2)
    have hv₁ : v 1 = 0 := by
      have he : (r : ℂ) * conj (v 1) = 0 := by
        simpa [w, Q, cv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, QuaternionSplit.secondGenerator] using h₀
      exact (map_eq_zero_iff conj conj.injective).mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hq))
    have hv₀ : v 0 = 0 := by
      have he : conj (v 0) = 0 := by
        simpa [w, Q, cv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, QuaternionSplit.secondGenerator] using h₁
      exact (map_eq_zero_iff conj conj.injective).mp he
    funext i
    fin_cases i <;> assumption
  let vals : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let cols : Fin 2 → Fin 2 → ℂ := ![v, w]
  have hvals : Function.Injective vals := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg Complex.im hij
      change Complex.I.im = (-Complex.I).im at h
      norm_num at h
    · have h := congrArg Complex.im hij
      change (-Complex.I).im = Complex.I.im at h
      norm_num at h
    · rfl
  have hcols (j : Fin 2) : f.HasEigenvector (vals j) (cols j) := by
    fin_cases j
    · exact hv
    · refine ⟨?_, hw₀⟩
      exact (Module.End.mem_eigenspace_iff).mpr hw
  have hLI := f.eigenvectors_linearIndependent' vals hvals cols hcols
  let C : M₂ := Matrix.of fun i j => cols j i
  have hdet : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).1 (Matrix.linearIndependent_cols_iff_isUnit.mp hLI)).ne_zero
  refine ⟨v, hv', fun h0 => hdet ?_⟩
  rw [show C.det = (metric 1 (-r) (v 0, v 1) : ℂ) from metric_of_conjugate_column r v, h0, Complex.ofReal_zero]

#print axioms exists_nonisotropic_split_eigenline_of_weil

open EmbeddingHodgeType.CM in
private theorem oriented_hodge_lines {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
    [NumberField.IsCMField E] (m : MarkedPeriod E) (σ : Emb E) (ho : m.orient σ = true) :
    m.holomorphicAt σ = (if σ = m.active then ℂ ∙ m.vector else ⊥) ∧
    m.antiholomorphicAt σ =
      (if σ = m.active then ℂ ∙ orthogonalVector (σ m.ξ).im (σ m.η).im m.vector else ⊤) := by
  unfold MarkedPeriod.holomorphicAt MarkedPeriod.antiholomorphicAt
  rw [ho]
  exact ⟨rfl, rfl⟩

private theorem active_lines_follow_weil {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
    [NumberField.IsCMField E] (m : MarkedPeriod E) (M : M₂) (r : ℝ)
    (hR : M * QuaternionSplit.secondGenerator (r : ℂ) =
      QuaternionSplit.secondGenerator (r : ℂ) * M.map conj)
    (hη : (m.active m.η).im = -r * (m.active m.ξ).im)
    (hv : M.mulVec ![m.vector.1, m.vector.2] = Complex.I • ![m.vector.1, m.vector.2]) :
    (∀ x ∈ m.holomorphicAt m.active, M.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2]) ∧
    (∀ x ∈ m.antiholomorphicAt m.active, M.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2]) := by
  have h := oriented_hodge_lines m m.active m.active_oriented
  have hplus : m.holomorphicAt m.active = ℂ ∙ m.vector := by simpa using h.1
  let u := orthogonalVector (m.active m.ξ).im (m.active m.η).im m.vector
  have hminus : m.antiholomorphicAt m.active = ℂ ∙ u := by simpa [u] using h.2
  have hscale (a : ℂ) (x : ℂ × ℂ) : (![ (a • x).1, (a • x).2 ] : Fin 2 → ℂ) = a • ![x.1, x.2] := by
    funext j
    fin_cases j <;> rfl
  constructor
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hplus ▸ hx)
    rw [hscale, Matrix.mulVec_smul, hv, smul_comm]
  · let Q := QuaternionSplit.secondGenerator (r : ℂ)
    let v : Fin 2 → ℂ := ![m.vector.1, m.vector.2]
    let w := Q.mulVec (fun j => conj (v j))
    have hw : M.mulVec w = -Complex.I • w := conjugate_column_opposite_eigenvalue M Q v hR hv
    have hu : (![u.1, u.2] : Fin 2 → ℂ) = ((m.active m.ξ).im : ℂ) • w := by
      funext j
      fin_cases j <;>
        simp [u, orthogonalVector, hη, w, Q, v, QuaternionSplit.secondGenerator, smul_eq_mul] <;> ring
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hminus ▸ hx)
    rw [hscale, hu, Matrix.mulVec_smul, Matrix.mulVec_smul, hw]
    simp only [smul_smul, mul_comm, mul_left_comm]

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The original arithmetic formula for a complex linear combination of
corestriction operators transports to the actual Weil action in every
rational marking intertwining those operators. -/
theorem native_weil_of_classical_operators {ι : Type*} [Fintype ι]
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (R : ι → End ℚ (A.variety.rationalCohomology 1)) (M : ι → Matrix Word Word ℂ) (c : ι → ℂ)
    (active : Fin 3) (W : SL(2, ℂ))
    (hCoordinates : ∀ j x, Mumford.QuaternionSector.sectorCoordinates τ (e (R j x)).val =
      (M j).mulVec (Mumford.QuaternionSector.sectorCoordinates τ (e x).val))
    (hCircle : weightOneAction (canonicalH1 A.variety) zI = ∑ j, c j • (R j).baseChange ℂ)
    (hMatrix : ∑ j, c j • M j = tensorMatrix (oneFactorMatrix active W.val)) :
    weightOneAction (canonicalH1 A.variety) zI = factorwiseAction
      (singleWordBasis (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
      (oneFactorMatrix active W.val) := by
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  have hBase (j : ι) (x : Complexification (A.variety.rationalCohomology 1)) : d.equivFun ((R j).baseChange ℂ x) =
      (M j).mulVecLin (d.equivFun x) := by
    refine TensorProduct.inductionOn (motive := fun y =>
      d.equivFun ((R j).baseChange ℂ y) = (M j).mulVecLin (d.equivFun y)) x ?_ ?_
    · intro s v
      rw [LinearMap.baseChange_tmul]
      have hD (u : A.variety.rationalCohomology 1) :
          d.equivFun (s ⊗ₜ[ℚ] u) = s • Mumford.QuaternionSector.sectorCoordinates τ (e u).val := by
        unfold d nativeCorestrictionWordBasis
        simp [rationalWordEquiv_tmul]
      rw [hD, hD, hCoordinates, map_smul]
      rfl
    · intro v w hv hw
      simp only [map_add, hv, hw]
  apply LinearMap.ext
  intro x
  apply d.equivFun.injective
  rw [hCircle]
  have hf : d.equivFun ((∑ j, c j • (R j).baseChange ℂ) x) =
      (∑ j, c j • M j).mulVec (d.equivFun x) := by
    ext w
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hBase,
      Matrix.mulVecLin_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hf, hMatrix]
  ext w
  have h := factorwiseAction_repr (singleWordBasis d) (oneFactorMatrix active W.val) x () w
  change (∑ u : Word, (∏ n, oneFactorMatrix active W.val n (w n) (u n)) * d.repr x u) =
    d.repr (factorwiseAction (singleWordBasis d) (oneFactorMatrix active W.val) x) w
  exact h.symm

/-- A marked period built from the split Weil eigenline inherits the
native Hodge lines and preserves any prescribed trace coefficients. -/
private theorem markedPeriod_of_native_weil_with_property
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) zI = factorwiseAction
      (singleWordBasis (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
      (oneFactorMatrix active W.val))
    (P : MarkedPeriod E → Prop)
    (hBuild : ∀ v : ℂ × ℂ, metric 1 (-(labels active b).re) v ≠ 0 →
      ∃ m : MarkedPeriod E, m.active = (τ active).restrictScalars ℚ ∧ m.vector = v ∧
        m.η = -(algebraMap F E b * m.ξ) ∧ (∀ i, m.orient ((τ i).restrictScalars ℚ) = true) ∧ P m) :
    ∃ m : MarkedPeriod E, m.active = (τ active).restrictScalars ℚ ∧
      m.η = -(algebraMap F E b * m.ξ) ∧
      (∀ i, m.orient ((τ i).restrictScalars ℚ) = true) ∧
      (∀ i, i ≠ active → m.holomorphicAt ((τ i).restrictScalars ℚ) = ⊥ ∧
        m.antiholomorphicAt ((τ i).restrictScalars ℚ) = ⊤) ∧
      (∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2]) ∧
      (∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2]) ∧ P m := by
  let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
  let B (i : Fin 3) := τ i (algebraMap F E b)
  have hB (i : Fin 3) : B i ≠ 0 := (map_ne_zero (τ i)).mpr ((map_ne_zero (algebraMap F E)).mpr hb)
  have he : B active = (labels active b).re := by
    change τ active (algebraMap F E b) = ((labels active b).re : ℂ)
    rw [← hLabels]
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal (labels active).toRingHom
      have him := congrArg Complex.im (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) b)
      change -(labels active b).im = (labels active b).im at him
      simp only [Complex.ofReal_im]
      linarith
  have hConj := nativeCorestrictionWordBasis_conjugation hK hE τ labels hLabels b hb z hz hn a ha hga A e
  obtain ⟨v, hv, hv₀⟩ := exists_nonisotropic_split_eigenline_of_weil (canonicalH1 A.variety) d active W hW B hB
    (labels active b).re he (algebraMap K ℂ z) hConj
  obtain ⟨m,hm,hx,hη,ho,hP⟩ := hBuild (v 0,v 1) hv₀
  have hW' : W.val * QuaternionSplit.secondGenerator ((labels active b).re : ℂ) =
      QuaternionSplit.secondGenerator ((labels active b).re : ℂ) * W.val.map conj := by
    rw [← he]
    exact active_weil_quaternion_commute (canonicalH1 A.variety) d active W.val hW B hB _ hConj
  have hi : (m.active m.η).im = -(labels active b).re * (m.active m.ξ).im := by
    have hb' : m.active (algebraMap F E b) = ((labels active b).re : ℂ) := by rw [hm]; exact he
    simp [hη, hb', Complex.mul_im]
  have hv' : W.val.mulVec ![m.vector.1, m.vector.2] = Complex.I • ![m.vector.1, m.vector.2] := by
    rw [hx]
    have hw : (![v 0, v 1] : Fin 2 → ℂ) = v := by funext j; fin_cases j <;> rfl
    simpa only [hw] using hv
  obtain ⟨hPlus,hMinus⟩ := active_lines_follow_weil m W.val (labels active b).re hW' hi hv'
  refine ⟨m, hm, hη, ho, ?_, hPlus,hMinus,hP⟩
  intro i hi
  have hne : (τ i).restrictScalars ℚ ≠ m.active := by
    rw [hm]
    intro h
    apply hi
    apply τ.injective
    ext x
    exact DFunLike.congr_fun h x
  simpa [hne] using oriented_hodge_lines m ((τ i).restrictScalars ℚ) (ho i)

/-- The actual marked first cohomology and the classical real signs
produce the auxiliary period and its trace coefficients. -/
theorem markedPeriod_of_native_weil
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) zI = factorwiseAction
      (singleWordBasis (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
      (oneFactorMatrix active W.val)) (hSplit : 0 < (labels active b).re)
    (hCompact : ∀ i, i ≠ active → (labels i b).re < 0) :
    ∃ m : MarkedPeriod E, m.active = (τ active).restrictScalars ℚ ∧
      m.η = -(algebraMap F E b * m.ξ) ∧
      (∀ i, m.orient ((τ i).restrictScalars ℚ) = true) ∧
      (∀ i, i ≠ active → m.holomorphicAt ((τ i).restrictScalars ℚ) = ⊥ ∧
        m.antiholomorphicAt ((τ i).restrictScalars ℚ) = ⊤) ∧
      (∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2]) ∧
      (∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2]) := by
  obtain ⟨m,hm,hη,ho,hLines,hPlus,hMinus,_⟩ :=
    markedPeriod_of_native_weil_with_property hK hE τ labels hLabels b hb z hz hn a ha hga A e
      active W hW (fun _ => True) (fun v hv => by
        obtain ⟨_,m,_,hm,hv,_,hη,ho⟩ :=
          markedPeriod_of_classical_split_period hK τ labels hLabels b active hSplit hCompact v hv
        exact ⟨m,hm,hv,hη,ho,True.intro⟩)
  exact ⟨m,hm,hη,ho,hLines,hPlus,hMinus⟩

/-- The exact marked Gaussian trace coefficients can use either
of the two canonical scales of the original real Weil eigenline. -/
theorem markedPeriod_of_native_weil_with_two_scales
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
      fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) zI = factorwiseAction
      (singleWordBasis (nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e))
      (oneFactorMatrix active W.val)) (hSplit : 0 < (labels active b).re)
    (hCompact : ∀ i, i ≠ active → (labels i b).re < 0)
    (ν : K) (hν : 0 < ((algebraMap K ℂ) ν).im) (hνc : TraceForm.cmFieldConjugation K ν = -ν) :
    ∃ (t : F) (m : MarkedPeriod E), (t = -1 ∨ t = b) ∧
      m.active = (τ active).restrictScalars ℚ ∧
      m.ξ = algebraMap K E ν * algebraMap F E t ∧ m.η = -(algebraMap F E b * m.ξ) ∧
      (∀ i, m.orient ((τ i).restrictScalars ℚ) = true) ∧
      (∀ ψ : Emb E, m.orient ψ = true ↔ 0 < (ψ (algebraMap K E ν)).im) ∧
      (∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1, x.2] = Complex.I • ![x.1, x.2]) ∧
      (∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1, x.2] = -Complex.I • ![x.1, x.2]) := by
  let P (m : MarkedPeriod E) := ∃ t : F, (t = -1 ∨ t = b) ∧
    m.ξ = algebraMap K E ν * algebraMap F E t ∧
    ∀ ψ : Emb E, m.orient ψ = true ↔ 0 < (ψ (algebraMap K E ν)).im
  obtain ⟨m,hm,hη,ho,_,hPlus,hMinus,t,ht,hξ,hOrient⟩ :=
    markedPeriod_of_native_weil_with_property hK hE τ labels hLabels b hb z hz hn a ha hga A e
      active W hW P (fun v hv => by
        obtain ⟨t,m,ht,hm,hv,hξ,hη,ho,hOrient⟩ :=
          markedPeriod_of_classical_split_period_with_two_scales hK ν hν hνc τ labels hLabels b active
            hSplit hCompact v hv
        exact ⟨m,hm,hv,hη,ho,t,ht,hξ,hOrient⟩)
  exact ⟨t,m,ht,hm,hξ,hη,ho,hOrient,hPlus,hMinus⟩

#print axioms markedPeriod_of_native_weil
#print axioms markedPeriod_of_native_weil_with_two_scales
#print axioms native_weil_of_classical_operators

end

end Mumford.QuaternionHodgeStructure

import MumfordUpstream.QuaternionAuxiliaryHermitianNorm
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import MumfordUpstream.PrimitiveHermitianSplitDensity

/-! Congruence of the actual compact and auxiliary Gram matrices gives
the Hermitian comparison on the modules used for marked transport. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped Matrix

noncomputable section

set_option maxHeartbeats 1300000

variable (b : CoverType)
private abbrev K := PrimitiveDeckField b

private theorem gram_evaluation {V : Type*} [AddCommGroup V] [Module (K b) V]
    (e : Basis (Fin 6) (K b) V) (H : V → V → K b)
    (L : V → V →ₗ[K b] K b) (R : V → V →ₛₗ[starRingEnd (K b)] K b)
    (hL : ∀ x y, L y x = H x y) (hR : ∀ x y, R x y = H x y)
    (x y : Fin 6 → K b) :
    H (e.equivFun.symm x) (e.equivFun.symm y) =
      star y ⬝ᵥ ((Matrix.of fun i j => H (e j) (e i)) *ᵥ x) := by
  have hLx : H (e.equivFun.symm x) (e.equivFun.symm y) = ∑ j, x j*H (e j) (e.equivFun.symm y) := by
    calc
      _ = L (e.equivFun.symm y) (e.equivFun.symm x) := (hL _ _).symm
      _ = _ := by
        rw [e.equivFun_symm_apply x,map_sum]
        simp only [map_smul,smul_eq_mul]
        simp only [hL]
  have hRy (j : Fin 6) : H (e j) (e.equivFun.symm y) = ∑ i, star (y i)*H (e j) (e i) := by
    calc
      _ = R (e j) (e.equivFun.symm y) := (hR _ _).symm
      _ = _ := by
        rw [e.equivFun_symm_apply y,map_sum]
        simp only [map_smulₛₗ,smul_eq_mul,starRingEnd_apply]
        simp only [hR]
  simp only [hLx,hRy,dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E)

private theorem auxiliary_conjugation_scalar (φ : E →ₐ[ℚ] ℂ) (a : K b) :
    TraceForm.cmFieldConjugation E (algebraMap (K b) E a) = algebraMap (K b) E (star a) := by
  let f := φ.comp (IsScalarTower.toAlgHom ℚ (K b) E)
  let w := f (primitiveDeckRoot b)
  have hw : IsPrimitiveRoot w b.coverDegree := (primitiveDeckRoot_isPrimitiveRoot b).map_of_injective f.injective
  have hf : f = primitiveDeckFieldEmbedding b w hw := by
    apply AdjoinRoot.algHom_ext
    exact (primitiveDeckFieldEmbedding_root b w hw).symm
  apply φ.injective
  calc
    _ = star (φ (algebraMap (K b) E a)) := TraceForm.cmFieldConjugation_embedding E φ _
    _ = f (star a) := by
      change star (f a) = f (star a)
      rw [hf]
      exact (primitiveDeckFieldEmbedding_star b w hw a).symm
    _ = _ := rfl

private def markedAuxLeft (y : E × E) : (E × E) →ₗ[K b] K b where
  toFun x := markedAuxiliaryHermitian b m x y
  map_add' x x' := by
    simp only [markedAuxiliaryHermitian,Prod.fst_add,Prod.snd_add,mul_add,map_add]
    ring
  map_smul' a x := by
    change markedAuxiliaryHermitian b m (a • x) y = a * markedAuxiliaryHermitian b m x y
    unfold markedAuxiliaryHermitian
    have he : m.ξ * TraceForm.cmFieldConjugation E y.1 * (a • x).1 +
        m.η * TraceForm.cmFieldConjugation E y.2 * (a • x).2 =
        a • (m.ξ * TraceForm.cmFieldConjugation E y.1 * x.1 +
          m.η * TraceForm.cmFieldConjugation E y.2 * x.2) := by
      simp only [Prod.smul_fst,Prod.smul_snd]
      simp only [Algebra.smul_def]
      ring
    rw [he,map_smul,smul_eq_mul]
    ring

private def markedAuxRight (φ : E →ₐ[ℚ] ℂ) (x : E × E) : (E × E) →ₛₗ[starRingEnd (K b)] K b where
  toFun y := markedAuxiliaryHermitian b m x y
  map_add' y y' := by
    simp only [markedAuxiliaryHermitian,Prod.fst_add,Prod.snd_add,mul_add,add_mul,map_add]
    ring
  map_smul' a y := by
    change markedAuxiliaryHermitian b m x (a • y) = star a * markedAuxiliaryHermitian b m x y
    unfold markedAuxiliaryHermitian
    have he : m.ξ * TraceForm.cmFieldConjugation E (a • y).1 * x.1 +
        m.η * TraceForm.cmFieldConjugation E (a • y).2 * x.2 =
        star a • (m.ξ * TraceForm.cmFieldConjugation E y.1 * x.1 +
          m.η * TraceForm.cmFieldConjugation E y.2 * x.2) := by
      simp only [Prod.smul_fst,Prod.smul_snd]
      simp only [Algebra.smul_def,map_mul,auxiliary_conjugation_scalar b φ]
      ring
    rw [he,map_smul,smul_eq_mul]
    ring

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
private abbrev C := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev H := compactPrimitiveHermitian b p hp ζ hζ

private def compactLeft (y : C b p hp ζ hζ) : (C b p hp ζ hζ) →ₗ[K b] K b where
  toFun x := H b p hp ζ hζ x y
  map_add' x x' := compactPrimitiveHermitian_add_left b p hp ζ hζ x x' y
  map_smul' a x := by
    change H b p hp ζ hζ (a • x) y = a * H b p hp ζ hζ x y
    rw [compactPrimitiveDeck_smul]
    exact compactPrimitiveHermitian_field_left b p hp ζ hζ a x y

private def compactRight (x : C b p hp ζ hζ) : (C b p hp ζ hζ) →ₛₗ[starRingEnd (K b)] K b where
  toFun y := H b p hp ζ hζ x y
  map_add' y y' := by
    let G := H b p hp ζ hζ
    change G x (y+y') = G x y+G x y'
    calc
      _ = primitiveDeckConjugation b (G (y+y') x) :=
        (compactPrimitiveHermitian_conjugate_swap b p hp ζ hζ x (y+y')).symm
      _ = primitiveDeckConjugation b (G y x+G y' x) :=
        congrArg (primitiveDeckConjugation b) (compactPrimitiveHermitian_add_left b p hp ζ hζ y y' x)
      _ = _ := by rw [map_add,compactPrimitiveHermitian_conjugate_swap,compactPrimitiveHermitian_conjugate_swap]
  map_smul' a y := by
    change H b p hp ζ hζ x (a • y) = primitiveDeckConjugation b a * H b p hp ζ hζ x y
    rw [compactPrimitiveDeck_smul]
    exact compactPrimitiveHermitian_field_right b p hp ζ hζ a x y

/-- The actual compact and auxiliary vector spaces are isometric as
Hermitian modules once their literal Gram matrices are congruent. -/
theorem markedAuxiliaryHermitian_isometry_of_gram
    (φ : E →ₐ[ℚ] ℂ) (e : Basis (Fin 6) (K b) (E × E)) (f : Basis (Fin 6) (K b) (C b p hp ζ hζ))
    (c : ℚ) (U : Matrix (Fin 6) (Fin 6) (K b)) (hUd : U.det ≠ 0)
    (hU : Uᴴ*compactPrimitiveHermitianGram b p hp ζ hζ f*U =
      algebraMap ℚ (K b) c • markedAuxiliaryHermitianGram b m e) :
    ∃ g : (E × E) ≃ₗ[K b] (C b p hp ζ hζ), ∀ x y,
      H b p hp ζ hζ (g x) (g y) = algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y := by
  have hUnit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hUd)
  let T := LinearEquiv.ofBijective U.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hUnit,Matrix.mulVec_surjective_iff_isUnit.mpr hUnit⟩
  let g := e.equivFun.trans (T.trans f.equivFun.symm)
  refine ⟨g,?_⟩
  intro x y
  let a := e.equivFun x
  let d := e.equivFun y
  change H b p hp ζ hζ (f.equivFun.symm (U *ᵥ a)) (f.equivFun.symm (U *ᵥ d)) = _
  have hC := gram_evaluation b f (H b p hp ζ hζ) (compactLeft b p hp ζ hζ)
    (compactRight b p hp ζ hζ) (fun _ _ => rfl) (fun _ _ => rfl) (U *ᵥ a) (U *ᵥ d)
  have hA := gram_evaluation b e (markedAuxiliaryHermitian b m) (markedAuxLeft b m)
    (markedAuxRight b m φ) (fun _ _ => rfl) (fun _ _ => rfl) a d
  change _ = star (U *ᵥ d) ⬝ᵥ (compactPrimitiveHermitianGram b p hp ζ hζ f *ᵥ (U *ᵥ a)) at hC
  change _ = star d ⬝ᵥ (markedAuxiliaryHermitianGram b m e *ᵥ a) at hA
  have ha : e.equivFun.symm a = x := e.equivFun.symm_apply_apply x
  have hd : e.equivFun.symm d = y := e.equivFun.symm_apply_apply y
  rw [ha,hd] at hA
  rw [hC,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    hU,Matrix.smul_mulVec,dotProduct_smul,← hA,smul_eq_mul]

/-- A unitary matrix in a primitive compact basis induces the
corresponding rational isometry on the actual compact module. -/
theorem compactPrimitiveHermitian_isometry_of_unitary_matrix
    (f : Basis (Fin 6) (K b) (C b p hp ζ hζ))
    (U : Matrix (Fin 6) (Fin 6) (K b)) (hUd : U.det ≠ 0)
    (hU : Uᴴ*compactPrimitiveHermitianGram b p hp ζ hζ f*U =
      compactPrimitiveHermitianGram b p hp ζ hζ f) :
    ∃ g : (C b p hp ζ hζ) ≃ₗ[K b] (C b p hp ζ hζ),
      LinearMap.toMatrix f f g.toLinearMap = U ∧
      ∀ x y, H b p hp ζ hζ (g x) (g y) = H b p hp ζ hζ x y := by
  have hUnit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hUd)
  let T := LinearEquiv.ofBijective U.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hUnit,Matrix.mulVec_surjective_iff_isUnit.mpr hUnit⟩
  let g := f.equivFun.trans (T.trans f.equivFun.symm)
  refine ⟨g,?_,?_⟩
  · ext i j
    rw [LinearMap.toMatrix_apply]
    change f.equivFun (f.equivFun.symm (U *ᵥ f.equivFun (f j))) i = _
    rw [f.equivFun.apply_symm_apply]
    have hsingle : f.equivFun (f j) = Pi.single j 1 := by
      funext k
      by_cases he : k = j
      · simp [he]
      · have he' : j ≠ k := Ne.symm he
        simp [he,he']
    rw [hsingle]
    simp [Matrix.mulVec_single]
  · intro x y
    let a := f.equivFun x
    let d := f.equivFun y
    let Q := H b p hp ζ hζ
    change Q (f.equivFun.symm (U *ᵥ a)) (f.equivFun.symm (U *ᵥ d)) = Q x y
    have hEval := gram_evaluation b f Q (compactLeft b p hp ζ hζ)
      (compactRight b p hp ζ hζ) (fun _ _ => rfl) (fun _ _ => rfl)
    have h₁ := hEval (U *ᵥ a) (U *ᵥ d)
    have h₂ := hEval a d
    change _ = star (U *ᵥ d) ⬝ᵥ (compactPrimitiveHermitianGram b p hp ζ hζ f *ᵥ (U *ᵥ a)) at h₁
    change _ = star d ⬝ᵥ (compactPrimitiveHermitianGram b p hp ζ hζ f *ᵥ a) at h₂
    have ha : f.equivFun.symm a = x := f.equivFun.symm_apply_apply x
    have hd : f.equivFun.symm d = y := f.equivFun.symm_apply_apply y
    rw [ha,hd] at h₂
    rw [h₁,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hU,← h₂]

/-- A split difference of the native Gram matrices and a complex
comparison give the module isometry required for marked transport. -/
theorem markedAuxiliaryHermitian_isometry_of_split_difference
    (φ : E →ₐ[ℚ] ℂ) (e : Basis (Fin 6) (K b) (E × E)) (f : Basis (Fin 6) (K b) (C b p hp ζ hζ))
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) (c : ℚ) :
    let A := algebraMap ℚ (K b) c • markedAuxiliaryHermitianGram b m e
    let B := compactPrimitiveHermitianGram b p hp ζ hζ f
    let σ := (primitiveDeckFieldEmbedding b z hz).toRingHom
    ∀ (F : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (K b)), F.det ≠ 0 →
      Fᴴ*Matrix.fromBlocks A 0 0 (-B)*F = Matrix.fromBlocks 0 1 1 0 →
      ∀ (P : Matrix (Fin 6) (Fin 6) ℂ), Pᴴ*σ.mapMatrix B*P = σ.mapMatrix A →
        ∃ g : (E × E) ≃ₗ[K b] (C b p hp ζ hζ), ∀ x y,
          H b p hp ζ hζ (g x) (g y) = algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y := by
  intro A B σ F hFd hF P hP
  have hB : B.IsHermitian := compactPrimitiveHermitianGram_star b p hp ζ hζ f
  have hBd : B.det ≠ 0 := compactPrimitiveHermitianGram_det_ne_zero b p hp ζ hζ f
  have hσ : Function.Semiconj σ star star := primitiveDeckFieldEmbedding_star b z hz
  have hBc : (σ.mapMatrix B).IsHermitian := hB.map σ hσ
  have hAc : (σ.mapMatrix A).IsHermitian := by
    rw [← hP]
    exact Matrix.isHermitian_conjTranspose_mul_mul P hBc
  have hA : A.IsHermitian := (Matrix.isHermitian_map_iff hσ σ.injective).mp hAc
  let J : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (K b) := Matrix.fromBlocks 0 1 1 0
  have hJm : J*J = 1 := by
    unfold J
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_zero,mul_one,add_zero,zero_add,Matrix.fromBlocks_one]
  have hJd : J.det ≠ 0 := by
    intro hJ₀
    have hh := congrArg Matrix.det hJm
    rw [Matrix.det_mul,hJ₀,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hAd : A.det ≠ 0 := by
    intro hA₀
    have hh : (Fᴴ*Matrix.fromBlocks A 0 0 (-B)*F).det = J.det := congrArg Matrix.det hF
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,hA₀,zero_mul,mul_zero,zero_mul] at hh
    exact hJd hh.symm
  obtain ⟨U,hUd,hU⟩ := primitiveHermitian_isometry_of_split_difference b z hz A B hA hB hAd hBd F hFd hF P hP
  exact markedAuxiliaryHermitian_isometry_of_gram b m p hp ζ hζ φ e f c U hUd hU

#print axioms markedAuxiliaryHermitian_isometry_of_gram
#print axioms compactPrimitiveHermitian_isometry_of_unitary_matrix
#print axioms markedAuxiliaryHermitian_isometry_of_split_difference

end

end Mumford.QuaternionHodgeStructure

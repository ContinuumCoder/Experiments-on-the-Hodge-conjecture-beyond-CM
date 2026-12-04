import MumfordUpstream.CubicCertifiedMarkedPositivePeriodChart
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import Mumford.BallDensity

/-! The signature coordinate chart and the witnessed compact Betti chart
have an open projective transition. Rational unitary density applies there
while retaining the actual marked period vector. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Matrix Filter Topology Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.BallPeriods Mumford.HermitianReflection MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private abbrev I := Mumford.BallPeriods.Index (Fin 5)

private def chartRatios (v : Fin 6 → ℂ) (j : Fin 5) : ℂ := v j.succ / v 0

private theorem chart_dehomogenize (v : Fin 6 → ℂ) (h : v 0 ≠ 0) :
    v = v 0 • Fin.cons 1 (chartRatios v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change v 0 = v 0 * 1
    rw [mul_one]
  · change v j.succ = v 0 * (v j.succ / v 0)
    rw [← mul_div_assoc, mul_comm (v 0), mul_div_cancel_right₀ _ h]

private theorem signature_dehomogenize (v : I → ℂ) (h : v (.inl ()) ≠ 0) :
    v = v (.inl ()) • liftAffine (affineCoordinate v) := by
  funext i
  cases i with
  | inl i =>
    cases i
    change v (.inl ()) = v (.inl ()) * 1
    rw [mul_one]
  | inr j =>
    change v (.inr j) = v (.inl ()) * (v (.inr j) / v (.inl ()))
    rw [← mul_div_assoc, mul_comm (v (.inl ())), mul_div_cancel_right₀ _ h]

private theorem positive_in_signature_chart (v : I → ℂ) (h : 0 < (form signature v v).re) :
    v (.inl ()) ≠ 0 ∧ radiusSq (affineCoordinate v) < 1 := by
  have hNorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := (mul_comm _ _).trans (Complex.mul_conj z)
  have hForm : form signature v v =
      ((Complex.normSq (v (.inl ())) - ∑ i : Fin 5, Complex.normSq (v (.inr i)) : ℝ) : ℂ) := by
    rw [form, Fintype.sum_sum_type]
    simp only [signature, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_one, Complex.ofReal_neg,
      Fintype.sum_unique, mul_one, mul_neg, neg_mul, hNorm, Finset.sum_neg_distrib,
      sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_sum]
  have h₀ : v (.inl ()) ≠ 0 := by
    intro hz
    rw [hForm, Complex.ofReal_re, hz, Complex.normSq_zero, zero_sub] at h
    exact (not_lt_of_ge (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))) (neg_pos.mp h)
  let s := v (.inl ())
  let w := affineCoordinate v
  have hv : v = s • liftAffine w := signature_dehomogenize v h₀
  have hI : (form signature v v).re = Complex.normSq s * (1 - radiusSq w) := by
    calc
      _ = (form signature (s • liftAffine w) (s • liftAffine w)).re := congrArg Complex.re (congrArg (fun u => form signature u u) hv)
      _ = _ := by
        rw [form_smul_left, form_smul_right, form_liftAffine, ← mul_assoc, hNorm,
          ← Complex.ofReal_mul, Complex.ofReal_re]
  have hs : 0 < Complex.normSq s := Complex.normSq_pos.mpr h₀
  rw [hI] at h
  exact ⟨h₀, by linarith [pos_of_mul_pos_right h hs.le]⟩

/-- A positive vector is a nonzero scalar multiple of the normalized
vector in its affine ball coordinates. -/
theorem exists_normalized_of_positive_signature (v : I → ℂ) (hv : 0 < (form signature v v).re) :
    ∃ (x : Fin 5 → ℂ) (c : ℂ), radiusSq x < 1 ∧ c ≠ 0 ∧ v = c • normalized x := by
  obtain ⟨hv₀,hBall⟩ := positive_in_signature_chart v hv
  let x := affineCoordinate v
  let t : ℂ := normalization x
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (normalization_pos x hBall).ne'
  refine ⟨x,v (.inl ()) / t,hBall,div_ne_zero hv₀ ht,?_⟩
  rw [normalized,smul_smul,show (normalization x : ℂ) = t from rfl,div_mul_cancel₀ _ ht]
  exact signature_dehomogenize v hv₀

private theorem continuous_liftAffine : Continuous (liftAffine : (Fin 5 → ℂ) → I → ℂ) := by
  apply continuous_pi
  intro i
  cases i with
  | inl j => exact continuous_const
  | inr j => exact continuous_apply j

private theorem transition_domain_open (A : (I → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ))
    (U : Set (Fin 5 → ℂ)) (hU : IsOpen U) :
    IsOpen {w | A (liftAffine w) 0 ≠ 0 ∧ chartRatios (A (liftAffine w)) ∈ U} := by
  let F (w : Fin 5 → ℂ) := A (liftAffine w)
  have hF : Continuous F := A.toLinearMap.continuous_of_finiteDimensional.comp continuous_liftAffine
  have h0 : Continuous (fun w => F w 0) := (continuous_apply 0).comp hF
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hw0 : F w 0 ≠ 0 := hw.1
  have hRat : ContinuousAt (fun w => chartRatios (F w)) w := by
    apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply i.succ).comp hF).continuousAt.div h0.continuousAt hw0
  exact inter_mem ((isOpen_compl_singleton.preimage h0).mem_nhds hw0)
    (hRat.preimage_mem_nhds (hU.mem_nhds hw.2))

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev E := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹

/-- In a signature normalization of the marked rational Hermitian form,
the rational unitary group reaches the same open of actual Betti period
coordinates. The conclusion gives the exact projective scalar on the moved vector. -/
theorem rational_unitary_reaches_compact_period_chart
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (H Hinv : Matrix I I (PrimitiveDeckField b))
    (hH : star H = H) (hHi : star Hinv = Hinv) (hHL : H * Hinv = 1) (hHR : Hinv * H = 1)
    (B Bi : Matrix I I ℂ) (hL : B * Bi = 1) (hR : Bi * B = 1)
    (hForm : star B * (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom.mapMatrix H * B = signatureMatrix)
    (φ : (I → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ) (r : ℝ) (hr : 0 < r)
    (hMetric : ∀ v : I → ℂ, (compactPeriodCupForm b p hp (φ v).val (φ v).val).re = r * (form signature v v).re)
    (e : E b p hp ζ hζ ≃ₗ[ℂ] (Fin 6 → ℂ)) (U : Set (Fin 5 → ℂ)) (hOpen : IsOpen U) (hne : U.Nonempty)
    (hPos : ∀ y ∈ U, (0 : ℝ) < (compactPeriodCupForm b p hp (e.symm (Fin.cons 1 y)).val (e.symm (Fin.cons 1 y)).val).re)
    (x : Fin 5 → ℂ) (hx : radiusSq x < 1) :
    ∃ (V : Matrix I I (PrimitiveDeckField b)) (y : Fin 5 → ℂ) (c : ℂ),
      star V * H * V = H ∧ y ∈ U ∧ c ≠ 0 ∧
      let w := (Bi * (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom.mapMatrix V * B).mulVec (normalized x)
      φ w = c • e.symm (Fin.cons 1 y) := by
  let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
  let A := φ.trans e
  let F (w : Fin 5 → ℂ) := A (liftAffine w)
  let O : Set (Fin 5 → ℂ) := {w | F w 0 ≠ 0 ∧ chartRatios (F w) ∈ U}
  have hO : IsOpen O := transition_domain_open A U hOpen
  have hPoint : ∃ q ∈ O, radiusSq q < 1 := by
    obtain ⟨y,hy⟩ := hne
    let u := φ.symm (e.symm (Fin.cons 1 y))
    have hu : φ u = e.symm (Fin.cons 1 y) := φ.apply_symm_apply _
    have hUpos := hPos y hy
    rw [← hu, hMetric] at hUpos
    obtain ⟨h₀,hball⟩ := positive_in_signature_chart u (pos_of_mul_pos_right hUpos hr.le)
    let q := affineCoordinate u
    let s := u (.inl ())
    have hAu : A u = Fin.cons 1 y := by
      change e (φ u) = _
      rw [hu,e.apply_symm_apply]
    have hLift : u = s • liftAffine q := signature_dehomogenize u h₀
    have hF : s • F q = Fin.cons 1 y := by
      rw [← hAu, hLift, map_smul]
    have h0 : s * F q 0 = 1 := congrFun hF 0
    have hNZ : F q 0 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h0
      exact (zero_ne_one : (0 : ℂ) ≠ 1) h0
    have hY : chartRatios (F q) = y := by
      funext i
      have hi : s * F q i.succ = y i := congrFun hF i.succ
      change F q i.succ / F q 0 = y i
      apply (div_eq_iff hNZ).mpr
      rw [← hi, mul_comm (s * F q i.succ), ← mul_assoc, mul_comm (F q 0), h0, one_mul]
    exact ⟨q,⟨hNZ,hY.symm ▸ hy⟩,hball⟩
  obtain ⟨V,hV,hW0,hWO⟩ := rational_unitary_hits_affine_open σ.toRingHom
    (primitiveDeckFieldEmbedding_star b ζ⁻¹ hRoot.inv)
    (primitiveDeckFieldEmbedding_dense b ζ⁻¹ hRoot.inv) H Hinv hH hHi hHL hHR B Bi hL hR hForm x hx O hO hPoint
  let w := (Bi * σ.toRingHom.mapMatrix V * B).mulVec (normalized x)
  let y := chartRatios (F (affineCoordinate w))
  let c := w (.inl ()) * F (affineCoordinate w) 0
  have hProd : c ≠ 0 := mul_ne_zero hW0 hWO.1
  refine ⟨V,y,c,hV,hWO.2,hProd,?_⟩
  have hLift : w = w (.inl ()) • liftAffine (affineCoordinate w) := signature_dehomogenize w hW0
  have hF : F (affineCoordinate w) = F (affineCoordinate w) 0 • Fin.cons 1 y :=
    chart_dehomogenize _ hWO.1
  apply e.injective
  change A w = e (c • e.symm (Fin.cons 1 y))
  have hAW : A w = w (.inl ()) • F (affineCoordinate w) := by
    exact (congrArg A hLift).trans (map_smul A _ _)
  rw [hAW,hF,smul_smul,map_smul,e.apply_symm_apply]

private abbrev CP (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p hp)

/-- The rational unitary translate of any positive signature coordinate
is the period of an actual certified member of the same family, with the
original compact deck-equivariant marking and its actual period class. -/
theorem exists_rational_unitary_into_certified_compact_period (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x₀ : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambdaValue x₀).points
      ∃ (hp : Function.Injective p),
        ∀ (H Hinv : Matrix I I (PrimitiveDeckField b)),
          star H = H → star Hinv = Hinv → H * Hinv = 1 → Hinv * H = 1 →
          ∀ (B Bi : Matrix I I ℂ), B * Bi = 1 → Bi * B = 1 →
            star B * (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom.mapMatrix H * B = signatureMatrix →
            ∀ (φ : (I → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ) (r : ℝ), 0 < r →
              (∀ v : I → ℂ, (compactPeriodCupForm b p hp (φ v).val (φ v).val).re = r * (form signature v v).re) →
              ∀ x : Fin 5 → ℂ, radiusSq x < 1 →
                ∃ (V : (Matrix I I (PrimitiveDeckField b))ˣ) (s : Fin 5 → ℂ),
                  let t := fixedBranchSlice a lambdaValue (x₀ + s)
                  let w := (Bi * (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom.mapMatrix
                    (V : Matrix I I (PrimitiveDeckField b)) * B).mulVec (normalized x)
                  star (V : Matrix I I (PrimitiveDeckField b)) * H * (V : Matrix I I (PrimitiveDeckField b)) = H ∧
                  ∃ hq : Function.Injective t.points,
                    restriction.certifies t ∧
                    ∃ (g : CP b p hp ≃ₜ CP b t.points hq) (α : compactPeriodBettiH1 b t.points hq),
                      α ≠ 0 ∧ α ∈ (compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ∧
                      α ∈ compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ ∧
                      Module.finrank ℂ ((compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ⊓
                        compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ : Submodule ℂ (compactPeriodBettiH1 b t.points hq)) = 1 ∧
                      (∀ z, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom z) =
                        schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hq ζ hζ).hom (g z)) ∧
                      ∃ c : ℂ, c ≠ 0 ∧ (φ w).val = c • Functor.singularCohomologyPullback
                        (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α := by
  obtain ⟨a,l,x₀,hp,W,e,U,hOpen,hNonempty,he,hImage⟩ :=
    exists_certified_marked_positive_period_chart b ζ hζ hRoot restriction
  refine ⟨a,l,x₀,hp,?_⟩
  intro H Hi hH hHi hHL hHR B Bi hL hR hForm φ r hr hMetric x hx
  let p := (fixedBranchSlice a l x₀).points
  obtain ⟨V,y,c,hV,hy,hc,hw⟩ := rational_unitary_reaches_compact_period_chart b p hp ζ hζ hRoot
    H Hi hH hHi hHL hHR B Bi hL hR hForm φ r hr hMetric e U hOpen hNonempty
    (fun y hy => (hImage y hy).1) x hx
  obtain ⟨s,hq,hCert,hJac,g,α,hα,hαP,hαE,hOne,hg,d,hd,hU⟩ := (hImage y hy).2
  let t := fixedBranchSlice a l (x₀ + s)
  have hHd : H.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hHL
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hVd : V.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hV
    rw [Matrix.det_mul,h,mul_zero] at he
    exact hHd he.symm
  have huv : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hVd)
  refine ⟨huv.unit,s,?_,hq,hCert,g,α,hα,hαP,hαE,hOne,hg,c*d,mul_ne_zero hc hd,?_⟩
  · rw [huv.unit_spec]
    exact hV
  · rw [huv.unit_spec,hw,Submodule.coe_smul,hU,smul_smul]

#print axioms rational_unitary_reaches_compact_period_chart
#print axioms exists_rational_unitary_into_certified_compact_period

end

end MumfordUpstream.CubicAmbientTopology

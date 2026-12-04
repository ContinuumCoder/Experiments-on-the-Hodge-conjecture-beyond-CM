import MumfordUpstream.QuaternionPrimitivePeriodLine
import MumfordUpstream.CyclicPeriodCompactGramSignature
import MumfordUpstream.WeightOneCharacterDefiniteDimension

/-! A Hermitian comparison sends the original marked auxiliary vector
to the positive cone in the actual compact period eigenspace. -/

namespace Mumford.QuaternionHodgeStructure

open Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.TopCup.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev A := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev X := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ
private abbrev P := compactPeriodVariety b p hp
private abbrev C := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
private abbrev T := scalarEndomorphism (K b) (primitiveDeckRoot b) (U := E × E)

variable (g : (E × E) ≃ₗ[K b] X b p hp ζ hζ)

private abbrev gℂ := LinearEquiv.baseChange ℚ ℂ _ _ (g.restrictScalars ℚ)
private abbrev L : Complexification (E × E) →ₗ[ℂ] compactPeriodBettiH1 b p hp :=
  (J b p hp ζ hζ).comp (gℂ b p hp ζ hζ g).toLinearMap

private theorem mapped_mem_inverse_deck_iff (v : Complexification (E × E)) :
    L b p hp ζ hζ g v ∈ C b p hp ζ hζ ↔ v ∈ Mumford.weightOneCharacter (T b) ζ⁻¹ := by
  let F := (g.restrictScalars ℚ).toLinearMap
  let e := gℂ b p hp ζ hζ g
  let D := compactPeriodPrimitiveDeck b p hp ζ hζ
  let J := J b p hp ζ hζ
  have h : F.comp (T b) = D.comp F := by
    apply LinearMap.ext
    intro x
    change g (primitiveDeckRoot b • x) = D (g x)
    rw [map_smul]
    exact (compactPrimitiveDeck_smul b p hp ζ hζ (primitiveDeckRoot b) (g x)).trans
      (congrArg (fun F : Module.End ℚ (X b p hp ζ hζ) => F (g x))
        (compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ))
  have hc : e ((T b).baseChange ℂ v) = D.baseChange ℂ (e v) := by
    have h' := congrArg (LinearMap.baseChange ℂ) h
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h'
    exact DFunLike.congr_fun h' v
  constructor
  · intro hv
    apply Mumford.mem_weightOneCharacter.mpr
    apply e.injective
    apply compactPrimitiveBettiInclusion_injective b p hp ζ hζ
    rw [hc,compactPrimitiveBettiInclusion_deck,map_smul,map_smul]
    exact sub_eq_zero.mp hv
  · intro hv
    have h' := congrArg J hc
    rw [Mumford.mem_weightOneCharacter.mp hv,map_smul,map_smul,compactPrimitiveBettiInclusion_deck] at h'
    exact sub_eq_zero.mpr h'.symm

private theorem mapped_cup_metric_scale (c : ℚ)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x,
      r * (compactPeriodCupForm b p hp (L b p hp ζ hζ g x) (L b p hp ζ hζ g x)).re =
        (c : ℝ) * Mumford.weightOnePolarizedMetric m.auxiliaryTracePolarization x := by
  let ψ := compactPrimitiveRationalCup b p hp ζ hζ
  let F := gℂ b p hp ζ hζ g
  let Q := m.auxiliaryTracePolarization.form
  have hTrace (x y : E × E) : ψ (g x) (g y) = c * Q x y := by
    rw [← compactPrimitiveHermitian_trace b p hp ζ hζ,hIso,
      div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,← Algebra.smul_def,map_smul,
      ← markedAuxiliaryHermitian_trace b m,smul_eq_mul]
  have hCmp (x y : Complexification (E × E)) :
      ψ.baseChange ℂ (F x) (F y) = (c : ℂ) * Q.baseChange ℂ x y := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy,mul_add]
    | tmul s x =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add,hy,hz,mul_add]
      | tmul t y =>
        simp only [F,gℂ,LinearEquiv.baseChange_tmul,LinearEquiv.restrictScalars_apply,
          LinearMap.BilinForm.baseChange_tmul,hTrace,Algebra.smul_def,map_mul]
        change ((c : ℂ) * ((Q x y : ℚ) : ℂ)) * (s * t) =
          (c : ℂ) * (((Q x y : ℚ) : ℂ) * (s * t))
        rw [mul_assoc]
  obtain ⟨r,hr,hR⟩ := compactPeriodComplexPoincareTrace_scale b p hp
  refine ⟨r,hr,?_⟩
  intro x
  have he := hCmp x (coefficientConjugation _ x)
  change ψ.baseChange ℂ (F x) ((g.restrictScalars ℚ).toLinearMap.baseChange ℂ
    (coefficientConjugation _ x)) = _ at he
  rw [baseChange_coefficientConjugation,compactPrimitiveRationalCup_complexification,
    compactPrimitiveBettiInclusion_conjugate,hR,← complexH1TopCup_at_zero] at he
  let y := L b p hp ζ hζ g x
  let u := fubiniStudyTopTrace (P b p hp) 0 (complexH1TopCup (P b p hp) 0 y
    (HodgeComparison.BettiConjugation.CM.Construction.conjugateBettiH1 (P b p hp) y))
  let w := Q.baseChange ℂ x (coefficientConjugation _ x)
  change (r : ℂ) * u = (c : ℂ) * w at he
  have h : (r : ℂ) * (Complex.I * u) = (c : ℂ) * (Complex.I * w) := by
    rw [mul_left_comm (r : ℂ),he,mul_left_comm Complex.I]
  have hRe := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,Complex.ratCast_im,
    zero_mul,sub_zero] at hRe
  exact hRe

/-- The positive input required for the native period orbit is automatic
for the transported original marked auxiliary vector. -/
theorem markedAuxiliaryPeriodVector_compact_positive
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (f : Basis (Fin 6) (K b) (X b p hp ζ hζ)) (c : ℚ) (hc : c ≠ 0)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y) :
    let v := markedAuxiliaryPeriodVector m
    let y := L b p hp ζ hζ g v
    y ∈ C b p hp ζ hζ ∧ 0 < (compactPeriodCupForm b p hp y y).re := by
  intro v y
  let N := (P b p hp).pureBettiSubspace 0 1 ⊓ C b p hp ζ hζ
  let L := L b p hp ζ hζ g
  let Paux := m.auxiliaryTracePolarization
  let W := N.comap L
  have hLi : Function.Injective L := (compactPrimitiveBettiInclusion_injective b p hp ζ hζ).comp
    (gℂ b p hp ζ hζ g).injective
  have hLR : L.range = (J b p hp ζ hζ).range := by
    unfold L
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (gℂ b p hp ζ hζ g).surjective,Submodule.map_top]
  have hN : N ≤ L.range := by
    rw [hLR,compactPrimitiveBettiInclusion_range b p hp ζ hζ hRoot]
    exact inf_le_right.trans le_sup_right
  have hW : W ≤ Mumford.weightOneCharacter (T b) ζ⁻¹ := fun x hx =>
    (mapped_mem_inverse_deck_iff b p hp ζ hζ g x).mp (show L x ∈ N from hx).2
  have hDimE : Module.finrank ℂ (C b p hp ζ hζ) = 6 := by
    obtain ⟨_,_,_,_,e,_⟩ := exists_compactPrimitiveGram_betti_coordinates b p hp ζ hζ hRoot f
    rw [← e.finrank_eq]
    simp
  have hNdim : Module.finrank ℂ N = 5 := by
    let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    exact (compactPeriodBetti_inverse_hodge_finranks b p hp ζ hζ hRoot hDimE).2
  have hWdim : Module.finrank ℂ W = 5 := by
    have h := (Submodule.equivMapOfInjective L hLi W).finrank_eq
    have he : W.map L = N := Submodule.map_comap_eq_of_le hN
    rw [he] at h
    exact h.trans hNdim
  have hv₀ : v ≠ 0 := by
    intro hv
    have he := congrArg (fun v => coordinates E v m.active) hv
    have hcoord : coordinates E v m.active = m.vector := by
      simp [v,markedAuxiliaryPeriodVector]
    rw [hcoord,map_zero,Pi.zero_apply] at he
    simpa [he,Mumford.BinaryPeriod.metric] using m.positive_line
  have hLine := markedAuxiliaryCharacterLine b m ζ⁻¹ hOrient
  have hv : v ∈ ((A m).holomorphic ⊓ Mumford.weightOneCharacter (T b) ζ⁻¹ :
      Submodule ℂ (Complexification (E × E))) :=
    hLine.symm ▸ Submodule.mem_span_singleton_self v
  have hAdim : Module.finrank ℂ ((A m).holomorphic ⊓ Mumford.weightOneCharacter (T b) ζ⁻¹ :
      Submodule ℂ (Complexification (E × E))) = 1 := by
    rw [hLine]
    exact finrank_span_singleton hv₀
  have hY : y ∈ C b p hp ζ hζ := (mapped_mem_inverse_deck_iff b p hp ζ hζ g v).mpr hv.2
  obtain ⟨r,hr,hScale⟩ := mapped_cup_metric_scale b m p hp ζ hζ g c hIso
  have hc₀ : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hRat (x : Complexification (E × E)) :
      (compactPeriodCupForm b p hp (L x) (L x)).re =
        (c : ℝ) / r * Mumford.weightOnePolarizedMetric Paux x := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hr).mpr
    rw [mul_comm _ r]
    exact hScale x
  have hRatio : 0 < (c : ℝ) / r := by
    by_contra h
    have hNeg : (c : ℝ) / r < 0 := lt_of_le_of_ne (not_lt.mp h) (div_ne_zero hc₀ hr)
    have hWP (x : Complexification (E × E)) (hx : x ∈ W) (hx₀ : x ≠ 0) :
        0 < Mumford.weightOnePolarizedMetric Paux x := by
      have h := compactPeriodCupForm_negative b p hp (L x) (show L x ∈ N from hx).1
        (fun hz => hx₀ (hLi (hz.trans (map_zero L).symm)))
      rw [hRat] at h
      exact pos_of_mul_neg_right h hNeg.le
    have hDim := Mumford.finrank_le_holomorphic_of_positive_character Paux (T b)
      (markedAuxiliary_root_isHodgeMap b m) ζ⁻¹ W hW hWP
    rw [hWdim,hAdim] at hDim
    omega
  refine ⟨hY,?_⟩
  change 0 < (compactPeriodCupForm b p hp (L v) (L v)).re
  rw [hRat]
  exact mul_pos hRatio (Paux.hodge_positive v hv.1 hv₀)

#print axioms markedAuxiliaryPeriodVector_compact_positive

end

end Mumford.QuaternionHodgeStructure

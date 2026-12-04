import MumfordUpstream.QuaternionSevenGaussianPullback
import MumfordUpstream.QuaternionGaussianCurvePairing
import MumfordUpstream.Mumford1969CyclesFromResolvedSupport
import MumfordUpstream.MumfordClassicalRationalMarking
import Mumford.MumfordSevenCyclotomic

/-! The conductor-seven exceptional cycles from resolved supports on the
certified Gaussian branch configuration selected by the period map. -/

namespace Mumford.MumfordSquare

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction (fubiniStudyClassQ)
open Mumford.AbelianProducts Mumford.AbelianPowerHodge Mumford.QuaternionTriple
open Mumford.QuaternionHodgeStructure Mumford.QuaternionMatrixDescent Mumford.QuadraticSemilinearDescent
open Mumford.QuaternionTensor
open Mumford.HodgeCircle Mumford.Betti Mumford.Contractions
open Mumford.PowerTensorCoordinates (FactorWord factorwiseAction)
open Mumford.ExteriorSquare (geometricCupComparison)
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.GaussianAuxiliaryCurves
open scoped MatrixGroups TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

private abbrev gaussian := CoverType.gaussian
private abbrev K := PrimitiveDeckField gaussian
private abbrev hK := primitiveDeckField_finrank gaussian
private abbrev ζ := positivePrimitiveDeckRoot gaussian
private abbrev hRoot := positivePrimitiveDeckRoot_isPrimitive gaussian
private abbrev hζ := hRoot.pow_eq_one
private abbrev ν := -primitiveDeckImaginary gaussian

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra F E] [IsScalarTower ℚ F E] [Algebra K E] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev cup (A : AbelianVariety) := geometricCupComparison A (canonicalH1 A.variety) rfl rfl
private abbrev labels (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) : Fin 3 → Emb E := fun i => (τ i).restrictScalars ℚ
private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev ellipticType := Mumford.QuadraticCompanion.chosenType hK σ

/-- Algebraic support for the marked words on the specified certified open.
The support may be given by resolved threefolds or by projected images of
curve correspondences. -/
def ClassicalGaussianSupports (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (restriction : PeriodBranchRestriction) : Prop :=
  ∀ (B : CMKnownResults.CM.HodgeRealization (markedHodge m))
    (R : CMKnownResults.CM.HodgeRealization ellipticType.hodgeStructure)
    (c : Fin 3 → ℂ) (lambda : ℂ) (x : Fin 5 → ℂ),
    let t := fixedBranchSlice c lambda x
    ∀ (hq : Function.Injective t.points), restriction.certifies t →
    let C := compactPeriodVariety gaussian t.points hq
    ∀ (f : C.toOver ⟶ B.abelianVariety.toOver)
      (v : (E × E) ≃ₗ[K] (compactPeriodRationalPrimitiveProjector gaussian t.points hq ζ hζ).range)
      (k : ℚ), 0 < k → (∀ u, pullback f 1 (B.comparison u) = k • (v u).val) →
    ∀ (q : GaussianEllipticCompanionData σ R),
      let L := auxiliaryCurveFactors C gaussianEllipticFactor
      let g := auxiliaryCurveMaps m B R C gaussianEllipticFactor f q.map
      ∀ hL : ∀ i, (L i).complexDimension = 1,
        let X := productOfCurves L
        let hX : X.complexDimension = 5 := productOfCurves_complexDimension L hL
        (∃ (r : ℕ) (V : Fin r → Variety) (hV : ∀ i, (V i).complexDimension = 3)
          (j : ∀ i, (V i).toOver ⟶ X.toOver),
          ∀ i : Bool × Word, pulledProjectedWord m B R L g τ i ∈
            ((resolvedThreefoldGysin hV hX j).baseChange ℂ).range) ∨
        ∃ (r : ℕ) (V : Fin r → Variety) (Z : ∀ i, CurveCorrespondence (V i) X)
          (P Q : Module.End ℚ (X.rationalCohomology 5)),
          (∀ a b, pairing X 5 5 (by rw [hX]) (P a) b = pairing X 5 5 (by rw [hX]) a (Q b)) ∧
          (∀ i, Q.baseChange ℂ (pulledProjectedWord m B R L g τ i) =
            pulledProjectedWord m B R L g τ i) ∧
          ∀ i, pulledProjectedWord m B R L g τ i ∈ ((P.comp (sumForward Z)).baseChange ℂ).range

omit [NumberField.IsCMField E] [NumberField.IsCMField K] [Algebra K ℂ]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E] in
private theorem gaussianOrientation_iff (ρ : Emb E) :
    0 < (ρ (algebraMap K E ν)).im ↔ ρ (algebraMap K E (primitiveDeckRoot gaussian)) = ζ⁻¹ := by
  have hz : ζ = Complex.I := positivePrimitiveDeckRoot_gaussian
  let x := ρ (algebraMap K E (primitiveDeckRoot gaussian))
  have hx : x^2 = -1 := by
    have h := congrArg (fun u : K => ρ (algebraMap K E u)) gaussian_primitiveDeckRoot_sq
    simpa only [x,map_pow,map_neg,map_one] using h
  have hProd : (x-Complex.I)*(x+Complex.I) = 0 := by
    linear_combination hx - Complex.I_sq
  change 0 < (ρ (algebraMap K E (-primitiveDeckRoot gaussian))).im ↔ x = ζ⁻¹
  rw [map_neg,map_neg,Complex.neg_im,hz,Complex.inv_I]
  change 0 < -x.im ↔ x = -Complex.I
  rcases mul_eq_zero.mp hProd with h | h
  · rw [sub_eq_zero.mp h]
    constructor
    · simp
    · intro he
      have hh := congrArg Complex.im he
      norm_num at hh
  · have hneg : x = -Complex.I := eq_neg_iff_add_eq_zero.mpr h
    simp [hneg]

private theorem exists_mumford_1969_cycles_basis_of_marked_gaussian_support
    (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (μ : F) (hμ₀ : μ ≠ 0) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (powerBasis : Basis (Fin 3) ℚ F) (hPower : ∀ j, powerBasis j = μ ^ j.val)
    (hPolynomial : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ μ)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ μ z))
    (m : MarkedPeriod E) (t₀ : F) (hScale : t₀ = -1 ∨ t₀ = μ)
    (hξ : m.ξ = algebraMap K E ν * algebraMap F E t₀)
    (hη : m.η = -(algebraMap F E μ * m.ξ))
    (hOrient : ∀ ρ : Emb E, m.orient ρ = true ↔
      ρ (algebraMap K E (primitiveDeckRoot gaussian)) = ζ⁻¹)
    (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (hm : m.active = labels τ active) (horient : ∀ i, m.orient (labels τ i) = true)
    (hplus : ∀ x ∈ m.holomorphicAt m.active, W.val.mulVec ![x.1,x.2] = Complex.I • ![x.1,x.2])
    (hminus : ∀ x ∈ m.antiholomorphicAt m.active, W.val.mulVec ![x.1,x.2] = -Complex.I • ![x.1,x.2])
    (restriction : PeriodBranchRestriction)
    (hSupports : ClassicalGaussianSupports m τ restriction) :
    ∃ (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, realLabels i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga A e w) ∧
      ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison M A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
        ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
          (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩ := by
  classical
  obtain ⟨B⟩ := Mumford.polarizedWeightOneH1Realized (markedHodge m) m.auxiliaryTracePolarization
  obtain ⟨R⟩ := Mumford.polarizedWeightOneH1Realized ellipticType.hodgeStructure ellipticType.polarization
  have hσ := gaussian_companionRoot_of_orientation m τ hOrient horient
  obtain ⟨s,hs,v₀,hv₀⟩ := markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale τ realLabels
    (fun i y => (hLabels i y).symm) m hE μ powerBasis hPower hPolynomial ν (Or.inr rfl) t₀ hScale hξ hη
  obtain ⟨c,lambda,x,hq,hCert,v,f,k,c₀,hk,hc₀,hPull,hCup⟩ :=
    exists_certified_marked_auxiliary_curve_pullback gaussian m ζ hζ B hRoot hOrient
      gaussianReferenceBranch gaussianReferenceBranch_injective v₀ s hs hv₀ restriction
  let t := fixedBranchSlice c lambda x
  obtain ⟨q⟩ := exists_gaussianEllipticCompanionData σ hσ R
  obtain ⟨hL,d,hd,hQ⟩ := gaussian_auxiliary_dual_curve_pairing_of_companionData t.points hq
    m hE τ B R q f (k^2*c₀) (mul_ne_zero (pow_ne_zero _ hk.ne') hc₀) hCup
  let C := compactPeriodVariety gaussian t.points hq
  let L := auxiliaryCurveFactors C gaussianEllipticFactor
  let g := auxiliaryCurveMaps m B R C gaussianEllipticFactor f q.map
  have hSupport := hSupports B R c lambda x hq hCert f v k hk hPull q hL
  have hEdim : finrank ℚ E = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K E,hK,hE]
  have hB : B.abelianVariety.variety.complexDimension = 6 := by
    have h := B.comparison.finrank_eq
    rw [Module.finrank_prod,hEdim,abelian_h1_finrank] at h
    omega
  have hR : R.abelianVariety.variety.complexDimension = 1 := by
    have h := R.comparison.finrank_eq
    rw [hK,abelian_h1_finrank] at h
    omega
  have hDim : 5 + 35 = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension := by
    rw [auxiliaryProduct_complexDimension B.abelianVariety R.abelianVariety hB hR]
  rcases hSupport with ⟨r,V,hV,j,hSup⟩ | ⟨r,V,Z,P,Q,hAdj,hFix,hSup⟩
  · exact exists_mumford_1969_cycles_basis_of_resolved_supports
      hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga μ hμ A hnonCM e m hη active W
      hW hm horient hplus hminus B R L hL g 35 hDim d hd hQ hV j hSup
  · exact exists_mumford_1969_cycles_basis_of_projected_curve_range
      hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga μ hμ A hnonCM e m hη active W
      hW hm horient hplus hminus B R L hL g 35 hDim d hd hQ Z P Q hAdj hFix hSup

/-- The original conductor-seven Weil marking supplies its auxiliary
period in either real component. Algebraic support on a nonempty
principal open of the certified locus gives the two exceptional cycles. -/
theorem exists_mumford_1969_cycles_basis_of_gaussian_resolved_supports
    (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (realLabels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (μ : F) (hμ₀ : μ ≠ 0)
    (powerBasis : Basis (Fin 3) ℚ F) (hPower : ∀ j, powerBasis j = μ ^ j.val)
    (hPolynomial : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ μ)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (hnonCM : ¬ A.HasCMH1)
    (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ μ z))
    (hσ : σ (primitiveDeckRoot gaussian) = -Complex.I)
    (active : Fin 3) (W : SL(2, ℂ))
    (hW : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis
        (nativeCorestrictionWordBasis hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga A e))
        (oneFactorMatrix active W.val))
    (hSplit : 0 < (realLabels active μ).re)
    (restriction : PeriodBranchRestriction)
    (hSupports : ∀ (t : F) (m : MarkedPeriod E), (t = -1 ∨ t = μ) →
      m.ξ = algebraMap K E ν * algebraMap F E t → m.η = -(algebraMap F E μ * m.ξ) →
      (∀ ρ : Emb E, m.orient ρ = true ↔ ρ (algebraMap K E (primitiveDeckRoot gaussian)) = ζ⁻¹) →
      ClassicalGaussianSupports m τ restriction) :
    ∃ (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, realLabels i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga A e w) ∧
      ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison M A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
        ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
          (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩ := by
  have hμ := Mumford.SevenGaussianGram.seventh_cubic_generator_not_rational μ powerBasis hPower
  obtain ⟨j,_,hj⟩ := exists_positive_seventh_embedding μ powerBasis hPower hPolynomial realLabels
  have hj' : active = j := by
    by_contra h
    exact (not_lt_of_ge hSplit.le) (hj active h)
  have hCompact (i : Fin 3) (hi : i ≠ active) : (realLabels i μ).re < 0 :=
    hj i (fun h => hi (h.trans hj'.symm))
  have hν : 0 < ((algebraMap K ℂ) ν).im := by
    change 0 < (σ (-primitiveDeckRoot gaussian)).im
    rw [map_neg,hσ,neg_neg]
    simp
  have hνc : TraceForm.cmFieldConjugation K ν = -ν := by
    apply σ.injective
    change σ (TraceForm.cmFieldConjugation K ν) = σ (-ν)
    rw [TraceForm.cmFieldConjugation_embedding K σ,map_neg]
    change star (-σ (primitiveDeckRoot gaussian)) = σ (-(-primitiveDeckRoot gaussian))
    rw [neg_neg,hσ,neg_neg]
    simp
  obtain ⟨t,m,ht,hm,hξ,hη,ho,hOrient,hplus,hminus⟩ :=
    markedPeriod_of_native_weil_with_two_scales hK hE τ realLabels hLabels μ hμ₀ z hz hn a ha hga
      A e active W hW hSplit hCompact ν hν hνc
  have hDeck (ρ : Emb E) : m.orient ρ = true ↔
      ρ (algebraMap K E (primitiveDeckRoot gaussian)) = ζ⁻¹ :=
    (hOrient ρ).trans (gaussianOrientation_iff ρ)
  exact exists_mumford_1969_cycles_basis_of_marked_gaussian_support hE τ realLabels hLabels
    μ hμ₀ hμ powerBasis hPower hPolynomial z hz hn a ha hga A hnonCM e m t ht hξ hη hDeck active W
    hW hm ho hplus hminus restriction (hSupports t m ht hξ hη hDeck)

#print axioms exists_mumford_1969_cycles_basis_of_gaussian_resolved_supports

/-- The split classical corestriction action supplies the rational
marking and the Weil operator comparison for the conductor-seven case. -/
theorem exists_mumford_1969_cycles_basis_of_classical_gaussian_supports
    {L ι : Type*} [Field L] [CharZero L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsAlgClosed L] [IsGalois K L] [Fintype ι]
    (hE : finrank K E = 3)
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (realLabels : Fin 3 ≃ (F →ₐ[ℚ] L))
    (hLabels : ∀ i x, realLabels i x = τ i (algebraMap F E x))
    (d : L ≃+* L) (hd : ∀ x : K, algebraMap K L (TraceForm.cmFieldConjugation K x) =
      d (algebraMap K L x)) (hτ : ∀ i x, τ i (TraceForm.cmFieldConjugation E x) = d (τ i x))
    (a₀ μ : F) (r : L) (hr : r ≠ 0) (hμ₀ : μ ≠ 0) (hrSq : ∀ i, realLabels i a₀ = r ^ 2)
    (hPolynomial : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (τC : Fin 3 ≃ (E →ₐ[K] ℂ)) (realLabelsC : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabelsC : ∀ i x, realLabelsC i x = τC i (algebraMap F E x))
    (c : L →ₐ[K] ℂ) (hc : ∀ i x, τC i x = c (τ i x))
    (hσ : σ (primitiveDeckRoot gaussian) = -Complex.I)
    (A : AbelianVariety) (hA : A.variety.complexDimension = 4) (hnonCM : ¬ A.HasCMH1)
    (ρ : corestrictionTensor τ realLabels a₀ μ r hr hμ₀ hrSq d →+* Module.End ℚ (H1 A))
    (op : ι → corestrictionTensor τ realLabels a₀ μ r hr hμ₀ hrSq d) (coeff : ι → ℂ)
    (active : Fin 3) (W : SL(2, ℂ))
    (hRealSplit : 0 < (realLabelsC active μ).re)
    (hCircle : weightOneAction (canonicalH1 A.variety) (Units.mk0 Complex.I Complex.I_ne_zero) =
      ∑ j, coeff j • (ρ (op j)).baseChange ℂ)
    (hMatrix : (∑ j, coeff j • (conjugateTensorEquiv realLabels a₀ μ r hr hμ₀ hrSq (op j).val).map c) =
      tensorMatrix (oneFactorMatrix active W.val))
    (restriction : PeriodBranchRestriction)
    (hSupports : ∀ (t : F) (m : MarkedPeriod E), (t = -1 ∨ t = μ) →
      m.ξ = algebraMap K E ν * algebraMap F E t → m.η = -(algebraMap F E μ * m.ξ) →
      (∀ ψ : Emb E, m.orient ψ = true ↔ ψ (algebraMap K E (primitiveDeckRoot gaussian)) = ζ⁻¹) →
      ClassicalGaussianSupports m τC restriction) :
    ∃ (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ μ)
      (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
      (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τC μ z))
      (M : FiniteGaloisIntermediateField ℚ (algebraicClosure ℚ ℂ)) (k : M →ₐ[ℚ] ℂ)
      (embeddings : Fin 3 ≃ (F →ₐ[ℚ] M)) (v : Basis FactorWord M (M ⊗[ℚ] H1 A))
      (b₀ : Basis (Fin 8) ℚ (H1 A)),
      (∀ i, realLabelsC i = k.comp (embeddings i)) ∧
      (∀ w, Mumford.HodgeCircle.extendCoefficients k (H1 A) (v w) =
        nativeCorestrictionWordBasis hK hE τC realLabelsC hLabelsC μ hμ₀ z hz hn a ha hga A e w) ∧
      ∃ Y : Fin 2 → RationalDimensionCycle (square A) 2,
        (∀ j, ∑ i, embeddings i (if j = 0 then μ else μ ^ 2) •
          ((2 * squarePolarizationScalar M A (cup A) b₀ v (fubiniStudyClassQ A.variety)) ^ 2 •
            squareOperatorComparison M A (cup A) b₀ v
              (Mumford.Contractions.extendCoefficients (exceptionalProjector i))) =
          (1 : M) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (Y j)) ∧
        ∃ (hY : ∀ j, (square A).rationalCycleClass 2 (Y j) ∈ squareMiddleHodgeClasses A)
          (β : Basis (Fin 2) ℚ (squareMiddleExceptionalQuotient A)),
          ∀ j, β j = (squareMiddleDivisorProducts A).mkQ ⟨(square A).rationalCycleClass 2 (Y j), hY j⟩ := by
  have hF : finrank ℚ F = 3 := by
    rw [← AlgHom.card ℚ F ℂ, ← Fintype.card_congr realLabelsC, Fintype.card_fin]
  obtain ⟨powerBasis,hPower⟩ := Mumford.SevenCyclotomic.exists_powerBasis_of_seventh_cubic hF μ hPolynomial
  have hNorm := Mumford.SevenGaussianGram.norm_seventh_cubic_eq_one μ powerBasis hPower hPolynomial
  have hSplit := (classical_corestriction_isMatrixRing_iff_norm hK hE τ realLabels hLabels d hd hτ
    a₀ μ r hr hμ₀ hrSq τC realLabelsC hLabelsC).mpr ⟨1, one_ne_zero, by rw [map_one, hNorm]⟩
  let a := (Mumford.QuadraticCompanion.chosenType hK σ).imaginaryElement
  obtain ⟨z,hz,hn,ha,hga,_,e,_,hCoordinates⟩ := exists_classical_rational_corestriction_marking
    hK hE τ realLabels hLabels d hd hτ a₀ μ r hr hμ₀ hrSq τC realLabelsC hLabelsC c hc A hA ρ hSplit
  have hW := native_weil_of_classical_operators hK hE τC realLabelsC hLabelsC μ hμ₀ z hz hn a ha hga A e
    (fun j => ρ (op j)) (fun j => (conjugateTensorEquiv realLabels a₀ μ r hr hμ₀ hrSq (op j).val).map c)
    coeff active W (fun j => hCoordinates (op j)) hCircle hMatrix
  exact ⟨z,hz,hn,a,ha,hga,e,exists_mumford_1969_cycles_basis_of_gaussian_resolved_supports
    hE τC realLabelsC hLabelsC μ hμ₀ powerBasis hPower hPolynomial z hz hn a ha hga A hnonCM e
    hσ active W hW hRealSplit restriction hSupports⟩

#print axioms exists_mumford_1969_cycles_basis_of_classical_gaussian_supports

end
end Mumford.MumfordSquare

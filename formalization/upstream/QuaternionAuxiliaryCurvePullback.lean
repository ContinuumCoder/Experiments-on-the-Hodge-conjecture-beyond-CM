import MumfordUpstream.QuaternionPrimitivePeriodNormalization
import MumfordUpstream.CurveTransposeComposition

/-! The marked isogeny comparison supplies a map from the original
compact curve to the auxiliary sixfold, with its cup class calibrated. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory MonoidalCategory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]
  [FiniteDimensional (PrimitiveDeckField b) E] (m : MarkedPeriod E)
variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev K := PrimitiveDeckField b
private abbrev H := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev X := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ

/-- The compact curve produces an algebraic map to the particular
auxiliary Hodge realization of the marked quaternionic sixfold. Its
pullback recovers the exact primitive inclusion, and its cup pairing
is the marked alternating form multiplied by the recorded scalar. -/
theorem exists_markedAuxiliary_curve_pullback
    (x₀ : 𝟙_ (Over Foundations.Scheme.ProjectiveSpace.complexBase) ⟶ (X b p hp).toOver)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (c : ℚ) (hc : c ≠ 0)
    (e : (E × E) ≃ₗ[K b] (P b p hp ζ hζ).range)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y)
    (hL : ((H m).holomorphic ⊓ Mumford.weightOneCharacter
      (scalarEndomorphism (K b) (primitiveDeckRoot b)) ζ⁻¹).map
      ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ) :
    ∃ (g : (X b p hp).toOver ⟶ B.abelianVariety.toOver) (k : ℚ),
      0 < k ∧ (∀ x, pullback g 1 (B.comparison x) = k • (e x).val) ∧
        ∀ x y, compactPeriodRationalCup b p hp (pullback g 1 (B.comparison x))
          (pullback g 1 (B.comparison y)) = (k ^ 2 * c) * m.auxiliaryTracePolarization.form x y := by
  obtain ⟨A,a,_,hA⟩ := exists_compactPeriod_primitiveAlbaneseFactor b p hp ζ hζ x₀
  obtain ⟨C,i,u,_,r,_,hi,hr,_,_,_,hU,_,_⟩ := hA
  obtain ⟨f,_,s,_,hs,_,_,_,_,_,hF,_,_⟩ :=
    markedAuxiliaryIsogeny_of_compact_period b m p hp ζ hζ hRoot B C c hc e hIso hL
  let g := (a ≫ u) ≫ f
  let k : ℚ := (s : ℚ) * r
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hFirst (y : (P b p hp ζ hζ).range) :
      pullback a 1 ((AbelianVariety.h1Pullback u) (C.comparison y)) = (r : ℚ) • y.val := by
    have h := LinearMap.congr_fun hU y
    rw [hi] at h
    change pullback a 1 ((r : ℚ)⁻¹ • (AbelianVariety.h1Pullback u) (C.comparison y)) = y.val at h
    rw [map_smul] at h
    exact (smul_inv_smul₀ hr' _).symm.trans (congrArg ((r : ℚ) • ·) h)
  have hSecond (x : E × E) :
      (AbelianVariety.h1Pullback f) (B.comparison x) = (s : ℚ) • C.comparison (e x) := by
    have h := hF x
    change (s : ℚ)⁻¹ • (AbelianVariety.h1Pullback f) (B.comparison x) = C.comparison (e x) at h
    exact (smul_inv_smul₀ hs' _).symm.trans (congrArg ((s : ℚ) • ·) h)
  have hPull (x : E × E) : pullback g 1 (B.comparison x) = k • (e x).val := by
    rw [show g = (a ≫ u) ≫ f from rfl, ← pullback_comp_eval, ← pullback_comp_eval]
    change pullback a 1 ((AbelianVariety.h1Pullback u) ((AbelianVariety.h1Pullback f) (B.comparison x))) = _
    rw [hSecond,map_smul,map_smul,hFirst,smul_smul]
  refine ⟨g,k,mul_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hr),hPull,?_⟩
  intro x y
  have hMarked : compactPrimitiveRationalCup b p hp ζ hζ (e x) (e y) =
      c * m.auxiliaryTracePolarization.form x y := by
    rw [← compactPrimitiveHermitian_trace, hIso, mul_div_assoc, ← Algebra.smul_def, map_smul,
      ← markedAuxiliaryHermitian_trace]
    rfl
  let B₀ := compactPeriodRationalCup b p hp
  rw [hPull,hPull]
  change B₀ (k • (e x).val) (k • (e y).val) = _
  rw [map_smul (B₀ (k • (e x).val)), map_smul B₀, LinearMap.smul_apply, smul_smul, ← pow_two]
  change k ^ 2 * compactPrimitiveRationalCup b p hp ζ hζ (e x) (e y) = _
  rw [hMarked,mul_assoc]

#print axioms exists_markedAuxiliary_curve_pullback

end

end Mumford.QuaternionHodgeStructure

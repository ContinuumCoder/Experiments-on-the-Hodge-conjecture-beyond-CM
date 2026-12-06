import MumfordUpstream.ComplexSpanningInvariance
import MumfordUpstream.CurveTransposeSupportedKernel
import MumfordUpstream.NormalizedCurveWordEvaluation
import MumfordUpstream.ThreefoldGysinCurveSupport

/-! A finite family of resolved supports for the geometric words gives
the detecting curve correspondences for the exceptional cycles. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM Mumford.Betti
open Mumford.AbelianProducts Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The sum of the Gysin maps from the specified resolved supports. -/
def resolvedThreefoldGysin {I : Type} [Fintype I] {W : I → Variety} {X : Variety}
    (hW : ∀ i, (W i).complexDimension = 3) (hX : X.complexDimension = 5)
    (f : ∀ i, (W i).toOver ⟶ X.toOver) :
    ((i : I) → (W i).rationalCohomology 1) →ₗ[ℚ] X.rationalCohomology 5 :=
  ∑ i, (pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX])).comp (LinearMap.proj i)

private theorem mem_rational_range_of_complexified {U V : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (G : U →ₗ[ℚ] V) (x : V)
    (h : (1 : ℂ) ⊗ₜ[ℚ] x ∈ (G.baseChange ℂ).range) : x ∈ G.range := by
  obtain ⟨w,hw⟩ := h
  let Q := G.range.mkQ
  have hQ : Q.comp G = 0 := by
    ext y
    exact (Submodule.Quotient.mk_eq_zero (p := G.range)).mpr (LinearMap.mem_range_self G y)
  have hz : (1 : ℂ) ⊗ₜ[ℚ] Q x = 0 := by
    rw [← LinearMap.baseChange_tmul, ← hw, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      hQ, LinearMap.baseChange_zero, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero (p := G.range)).mp
    ((MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff (Q x)).mp hz)

/-- Actual forward curve correspondences whose complexified images
contain the sixteen projected words give the detecting transposes.
This also applies to correspondences obtained directly from surface
families over finite covers of the parameter line. -/
theorem exists_curve_transpose_detection_of_projectedWord_range_afterProjection
    {ε : TypeHodgeStructure.CMEmbeddingType K}
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]))
        (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0)
    {I : Type} [Fintype I] {V : I → Variety} (Z : ∀ i, CurveCorrespondence (V i) (productOfCurves C))
    (P A : Module.End ℚ ((productOfCurves C).rationalCohomology 5))
    (hAdj : ∀ x y, pairing (productOfCurves C) 5 5
      (by rw [productOfCurves_complexDimension C hC]) (P x) y =
        pairing (productOfCurves C) 5 5 (by rw [productOfCurves_complexDimension C hC]) x (A y))
    (hFix : ∀ i : Bool × Word, A.baseChange ℂ (pulledProjectedWord m B R C g τ i) =
      pulledProjectedWord m B R C g τ i)
    (hSup : ∀ i : Bool × Word, pulledProjectedWord m B R C g τ i ∈
      ((P.comp (sumForward Z)).baseChange ℂ).range) :
    let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
    ∃ (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5)),
      let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
      ((S.subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun i : Bool × Word => projectedOrientedWord B R τ i.1 i.2)) ∧
      Function.Injective ((sumTranspose Z).comp (T.comp S.subtype)) := by
  classical
  let hX := productOfCurves_complexDimension C hC
  let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
  let G := P.comp (sumForward Z)
  obtain ⟨D,hD,_,hND⟩ := exists_pulledNormalizedCube_of_dual_pairing m B R C g τ
    hK hE n hn hC d hd hQ
  let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
  let r := T.comp S.subtype
  have hSpan : (S.subtype.baseChange ℂ).range ≤ ((G.baseChange ℂ).range).comap (T.baseChange ℂ) := by
    rw [hD]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hSup i
  have hGen (u : S) : r u ∈ G.range := by
    apply mem_rational_range_of_complexified
    have h := hSpan (LinearMap.mem_range_self (S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u))
    change T.baseChange ℂ ((S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u)) ∈
      (G.baseChange ℂ).range at h
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul] at h
    exact h
  let F := A.baseChange ℂ - LinearMap.id
  have hFixSpan : (S.subtype.baseChange ℂ).range ≤ F.ker.comap (T.baseChange ℂ) := by
    rw [hD]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change F (pulledProjectedWord m B R C g τ j) = 0
    dsimp only [F]
    rw [LinearMap.sub_apply,LinearMap.id_apply,hFix,sub_self]
  have hFixRational (u : S) : A (r u) = r u := by
    have h := hFixSpan (LinearMap.mem_range_self (S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u))
    change F (T.baseChange ℂ ((S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u))) = 0 at h
    dsimp only [F] at h
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.baseChange_tmul,← TensorProduct.tmul_sub] at h
    exact sub_eq_zero.mp ((MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff
      (A (r u) - r u)).mp h)
  exact ⟨D,hD,sumTranspose_injective_on_projected_subspace Z hX r P A hAdj hFixRational hGen hND⟩

/-- The range of the curve actions itself may contain the sixteen
projected words. -/
theorem exists_curve_transpose_detection_of_projectedWord_range
    {ε : TypeHodgeStructure.CMEmbeddingType K}
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]))
        (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0)
    {I : Type} [Fintype I] {V : I → Variety} (Z : ∀ i, CurveCorrespondence (V i) (productOfCurves C))
    (hSup : ∀ i : Bool × Word, pulledProjectedWord m B R C g τ i ∈
      ((sumForward Z).baseChange ℂ).range) :
    let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
    ∃ (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5)),
      let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
      ((S.subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun i : Bool × Word => projectedOrientedWord B R τ i.1 i.2)) ∧
      Function.Injective ((sumTranspose Z).comp (T.comp S.subtype)) := by
  apply exists_curve_transpose_detection_of_projectedWord_range_afterProjection
    m B R C hC g hK hE τ n hn d hd hQ Z LinearMap.id LinearMap.id
  · intro x y
    rfl
  · intro i
    rw [LinearMap.baseChange_id,LinearMap.id_apply]
  · simpa only [LinearMap.id_comp] using hSup

/-- The same resolved supports can be used for all sixteen complex
words. Their Gysin maps then contain the rational cube, and the
middle cup pairing makes their curve transposes detect it. -/
theorem exists_curve_transposes_of_supported_projected_words
    {ε : TypeHodgeStructure.CMEmbeddingType K}
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Fin 5 → Variety) (hC : ∀ i, (C i).complexDimension = 1)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension)
    (d : Bool × Word → ℂ) (hd : ∀ i, d i ≠ 0)
    (hQ : ∀ (i j : Bool × Word),
      LinearMap.BilinForm.baseChange ℂ (pairingLinear (productOfCurves C) 5 5
        (by rw [productOfCurves_complexDimension C hC]))
        (pulledProjectedWord m B R C g τ (!i.1,i.2))
        (pulledProjectedWord m B R C g τ j) = if i = j then d i else 0)
    {I : Type} [Fintype I] {W : I → Variety} (hW : ∀ i, (W i).complexDimension = 3)
    (f : ∀ i, (W i).toOver ⟶ (productOfCurves C).toOver)
    (hSup : ∀ i : Bool × Word, pulledProjectedWord m B R C g τ i ∈
      ((resolvedThreefoldGysin hW (productOfCurves_complexDimension C hC) f).baseChange ℂ).range) :
    let X := productOfCurves C
    let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
    ∃ (D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5)),
      let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
      ((S.subtype.baseChange ℂ).range =
        Submodule.span ℂ (Set.range fun i : Bool × Word => projectedOrientedWord B R τ i.1 i.2)) ∧
      ∃ (z : ∀ i, RationalDimensionCycle (W i) 2) (L : (Σ i, (z i).support) → Variety)
        (Z : ∀ i, CurveCorrespondence (L i) X),
        Function.Injective ((sumTranspose Z).comp (T.comp S.subtype)) := by
  classical
  let X := productOfCurves C
  let hX := productOfCurves_complexDimension C hC
  let T := pullback (auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g) 5
  let G := resolvedThreefoldGysin hW hX f
  obtain ⟨D,hD,_,hND⟩ := exists_pulledNormalizedCube_of_dual_pairing m B R C g τ
    hK hE n hn hC d hd hQ
  let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
  let r := T.comp S.subtype
  have hSpan : (S.subtype.baseChange ℂ).range ≤ ((G.baseChange ℂ).range).comap (T.baseChange ℂ) := by
    rw [hD]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hSup i
  have hGen (u : S) : ∃ v : ∀ i, (W i).rationalCohomology 1,
      r u = ∑ i, pushforward (f i) 1 5 5 (by simp [hW i]) (by simp [hX]) (v i) := by
    have hu : (S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u) ∈ (S.subtype.baseChange ℂ).range :=
      LinearMap.mem_range_self _ _
    have hU : (1 : ℂ) ⊗ₜ[ℚ] (r u) ∈ (G.baseChange ℂ).range := by
      have he := hSpan hu
      change T.baseChange ℂ ((S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u)) ∈
        (G.baseChange ℂ).range at he
      have hPure : T.baseChange ℂ ((S.subtype.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] u)) =
          (1 : ℂ) ⊗ₜ[ℚ] (r u) := by
        rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
        rfl
      exact hPure ▸ he
    obtain ⟨v,hv⟩ := mem_rational_range_of_complexified G (r u) hU
    exact ⟨v,hv.symm.trans (by simp only [G,resolvedThreefoldGysin,LinearMap.sum_apply,
      LinearMap.comp_apply,LinearMap.proj_apply])⟩
  exact ⟨D,hD,exists_detecting_curve_transposes_of_resolved_supports hW hX f r hGen hND⟩

#print axioms exists_curve_transposes_of_supported_projected_words
#print axioms exists_curve_transpose_detection_of_projectedWord_range
#print axioms exists_curve_transpose_detection_of_projectedWord_range_afterProjection

end
end Mumford.QuaternionHodgeStructure

import MumfordUpstream.CubicDivisorIntegral
import MumfordUpstream.CubicWitnessIrreducible
import MumfordUpstream.CubicWitnessStrictProjectivity
import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
import OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage

/-! Integrality of the actual strict divisor follows by taking the scheme
image of the integral open cubic away from the two marked points. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicFormsModel CubicCompactPivotChart CubicWitnessIrreducible
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev A := witnessCoefficients
private abbrev Z := cubicDivisorScheme A
private abbrev d := cubicDivisorToAmbient A

theorem witnessCompactCubic_isIntegral : IsIntegral Z :=
  cubicDivisorScheme_isIntegral_of_chartQuotients A witnessChartHomogeneousQuotient_isDomain

private theorem witnessCompactPoints_le_finiteOpen : witnessCompactPoints ⊆ finiteOpen := by
  rintro _ ⟨j,rfl⟩
  unfold witnessFiniteAffineEmbedding
  simp only [← Category.assoc]
  exact ⟨_,rfl⟩

/-- The coordinate point over the infinity origin avoids both centers, which
lie in the finite affine-base chart. -/
theorem nonempty_witnessCubicOutside : Nonempty (↥(pullback (C := Scheme) witnessModelOutside.ι d)) := by
  let cp := IsLocalRing.closedPoint ℂ
  let u := cubicChartZPoint A true 0
  let j := u ≫ divisorChartImmersion A true
  let x := (u ≫ chartDivisorInclusion A true) cp
  have he : (j ≫ d) cp = chartImmersion true x := by
    change ((u ≫ divisorChartImmersion A true) ≫ d) cp = _
    rw [Category.assoc, divisorChart_comm A true, ← Category.assoc]
    rfl
  have hn : chartImmersion true x ∉ witnessCompactPoints := by
    intro h
    have hFinite := witnessCompactPoints_le_finiteOpen h
    have hInfinity : chartImmersion true x ∈ infinityOpen := ⟨x,rfl⟩
    have hBoth : chartImmersion true x ∈ overlapImmersion.opensRange := by
      rw [overlap_opensRange]
      exact ⟨hFinite,hInfinity⟩
    obtain ⟨z,hz⟩ := hBoth
    have hz' : chartImmersion true (overlapToInfinity z) = chartImmersion true x := by
      change (overlapToChart true ≫ chartImmersion true) z = _
      rwa [ambientChartOverlap_comm]
    have hX := (cubicChartZPoint_mem_overlap A 0).mp
      (show x ∈ overlapToInfinity.opensRange from ⟨z,(chartImmersion true).isOpenEmbedding.injective hz'⟩)
    exact hX rfl
  have hRange : Set.range (j ≫ d) ⊆ Set.range witnessModelOutside.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y cp, he]
    exact ⟨⟨_,hn⟩,rfl⟩
  let r := IsOpenImmersion.lift witnessModelOutside.ι (j ≫ d) hRange
  have hr : r ≫ witnessModelOutside.ι = j ≫ d := IsOpenImmersion.lift_fac _ _ _
  exact ⟨(pullback.lift r j hr) cp⟩

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev R := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD

theorem nonempty_witnessStrictInverseOutside : Nonempty
    (((witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫
      (M h₀ h₁ hA hdet D hD).toBase) ⁻¹ᵁ witnessModelOutside).toScheme) := by
  let m := M h₀ h₁ hA hdet D hD
  let i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  obtain ⟨f,H⟩ := witnessStrictOutside_isPullback h₀ h₁ hA hdet D hD
  obtain ⟨y⟩ := nonempty_witnessCubicOutside
  refine ⟨⟨f y,?_⟩⟩
  have h : f ≫ (i ≫ m.toBase) = pullback.fst m.outside.ι d ≫ m.outside.ι := by
    rw [← Category.assoc, H.w, Category.assoc, m.modelInclusion_toBase true]
    rfl
  change (f ≫ (i ≫ m.toBase)) y ∈ witnessModelOutside
  rw [h]
  exact (pullback.fst m.outside.ι d y).property

private def witnessGlobalRegularPullbackIsoOutside :
    pullback witnessModelOutside.ι d ≅ (R h₀ h₁ hA hdet D hD).toScheme := by
  let m := M h₀ h₁ hA hdet D hD
  let U := m.outside
  let k := m.outsideInclusion
  let a := pullback.fst U.ι d
  let b := pullback.snd U.ι d
  let p := pullback.fst m.toBase d
  let t := pullback.snd m.toBase d
  let O := R h₀ h₁ hA hdet D hD
  have hk : k ≫ m.toBase = U.ι := m.modelInclusion_toBase true
  have hV : IsPullback b a d (k ≫ m.toBase) := by
    rw [hk]
    exact (IsPullback.of_hasPullback U.ι d).flip
  let r := pullback.lift (a ≫ k) b (by rw [Category.assoc]; exact hV.w.symm)
  have hr₀ : r ≫ p = a ≫ k := pullback.lift_fst _ _ _
  have hr₁ : r ≫ t = b := pullback.lift_snd _ _ _
  have hT : IsPullback (r ≫ t) a d (k ≫ m.toBase) := hr₁.symm ▸ hV
  have hR := hT.of_right hr₀ (IsPullback.of_hasPullback m.toBase d).flip
  let : IsOpenImmersion r := MorphismProperty.of_isPullback hR.flip inferInstance
  have hRange : r.opensRange = O := by
    have e := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hR.flip (⊤ : U.toScheme.Opens)
    rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange] at e
    have h := m.outsideInclusion_preimage
    rw [U.opensRange_ι] at h
    rw [e, ← h, ← Scheme.Hom.comp_preimage]
    rfl
  exact IsOpenImmersion.isoOfRangeEq r O.ι (by
    rw [← Scheme.Hom.coe_opensRange, hRange, ← Scheme.Hom.coe_opensRange, O.opensRange_ι])

theorem witnessStrict_isIntegral :
    IsIntegral (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD) := by
  let m := M h₀ h₁ hA hdet D hD
  let s := R h₀ h₁ hA hdet D hD
  let v := pullback.snd witnessModelOutside.ι d
  let : IsIntegral Z := witnessCompactCubic_isIntegral
  let : Nonempty (↥(pullback (C := Scheme) witnessModelOutside.ι d)) := nonempty_witnessCubicOutside
  let : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (pullback.snd witnessModelOutside.ι d))
  let : IsIntegral (pullback witnessModelOutside.ι d) := isIntegral_of_isOpenImmersion v
  let E := witnessGlobalRegularPullbackIsoOutside h₀ h₁ hA hdet D hD
  let : IsIntegral s.toScheme := IsIntegral.of_isIso E.hom
  have : IsProper m.toBase := witnessCompactModification_proper h₀ h₁ hA hdet D hD
  have : IsLocallyNoetherian cubicAmbientScheme := LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  have : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let p := pullback.fst m.toBase d
  let : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase d))
  let : IsLocallyNoetherian (pullback m.toBase d) := LocallyOfFiniteType.isLocallyNoetherian p
  let : QuasiCompact (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD) := inferInstanceAs (QuasiCompact (s.ι ≫ p))
  exact OAI.AlgebraicGeometry.Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral
    (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD)

/-- The compact divisor itself is the integral smooth projective variety
used by the projective de Rham–Betti comparison. -/
def witnessStrictIntegralProjective
    (P : ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex)
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) : IntegralProjectiveVariety :=
  ⟨witnessStrictSmoothProjective h₀ h₁ hA hdet D hD P hS, witnessStrict_isIntegral h₀ h₁ hA hdet D hD⟩

#print axioms witnessCompactCubic_isIntegral
#print axioms nonempty_witnessStrictInverseOutside
#print axioms witnessStrict_isIntegral
#print axioms witnessStrictIntegralProjective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

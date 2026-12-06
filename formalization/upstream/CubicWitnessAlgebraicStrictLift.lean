import MumfordUpstream.CubicWitnessLocalRelativeLift
import MumfordUpstream.CubicWitnessCenterComplexPoints
import MumfordUpstream.CubicWitnessAlgebraicStrictTransform
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemeClosed

/-! The intrinsic relative lift on the actual affine modification has
support in the analytification of the algebraic strict transform. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicResolutionPunctureLift
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev π := witnessModificationLocalProjection h₀ h₁ hA hdet D hD
private abbrev i := witnessFiniteAffineDivisorInclusion witnessCoefficients
private abbrev T := pullback (π h₀ h₁ hA hdet D hD).left i.left
private abbrev a := pullback.fst (π h₀ h₁ hA hdet D hD).left i.left
private abbrev b := pullback.snd (π h₀ h₁ hA hdet D hD).left i.left

private abbrev regularPullback := witnessFiniteStrictRegularOpen h₀ h₁ hA hdet D hD
private abbrev f := witnessFiniteStrictParameter h₀ h₁ hA hdet D hD

private theorem totalPullback_isClosedImmersion :
    IsClosedImmersion (a h₀ h₁ hA hdet D hD) := by
  have hi : IsClosedImmersion i.left := by
    change IsClosedImmersion ((CubicCompactAffineChart.compactCubicAffineToAmbient witnessCoefficients false).left ≫
      witnessFiniteAmbientAffineIso.inv.left)
    have hQ : IsClosedImmersion (CubicCompactAffineChart.compactCubicAffineToAmbient witnessCoefficients false).left :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    infer_instance
  infer_instance

private theorem strictImage_factors :
    ∃ u : (f h₀ h₁ hA hdet D hD).image ⟶ T h₀ h₁ hA hdet D hD,
      u ≫ a h₀ h₁ hA hdet D hD = (f h₀ h₁ hA hdet D hD).imageι := by
  let u := a h₀ h₁ hA hdet D hD
  have : IsClosedImmersion u := totalPullback_isClosedImmersion h₀ h₁ hA hdet D hD
  let e := asIso u.toImage
  let h := (regularPullback h₀ h₁ hA hdet D hD).ι.le_ker_comp u
  refine ⟨Scheme.IdealSheafData.inclusion h ≫ e.inv, ?_⟩
  have hu : e.inv ≫ u = u.imageι :=
    (congrArg (e.inv ≫ ·) u.toImage_imageι.symm).trans (e.inv_hom_id_assoc _)
  rw [Category.assoc, hu, Scheme.IdealSheafData.inclusion_subschemeι]

private abbrev ρ := witnessModificationLocalAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev X := witnessModificationLocalPoints h₀ h₁ hA hdet D hD
private abbrev k := witnessFiniteAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

private theorem from_strictImage_projects_to_cubic
    (x : X h₀ h₁ hA hdet D hD)
    (hx : x ∈ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD))) :
    ρ h₀ h₁ hA hdet D hD x ∉ ambientComplement := by
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨u, hu⟩ := strictImage_factors h₀ h₁ hA hdet D hD
  let a' := a h₀ h₁ hA hdet D hD
  let b' := b h₀ h₁ hA hdet D hD
  let π' := π h₀ h₁ hA hdet D hD
  have hp : u ≫ b' ≫ i.left = (k h₀ h₁ hA hdet D hD).left ≫ π'.left := by
    rw [← pullback.condition, ← Category.assoc, hu]
    rfl
  have hBase : (u ≫ b') ≫ (affineSchemeOver ℂ
      (CubicCompactAffineChart.CompactAffineRingAt witnessCoefficients false)).hom =
      (witnessFiniteAlgebraicStrictTransform h₀ h₁ hA hdet D hD).hom := by
    rw [← i.w, ← Category.assoc (u ≫ b') i.left, Category.assoc u b', hp, Category.assoc, π'.w,
      (k h₀ h₁ hA hdet D hD).w]
  let z : schemeComplexPoints (affineSchemeOver ℂ (CubicCompactAffineChart.CompactAffineRingAt witnessCoefficients false)) :=
    Over.homMk (w.left ≫ u ≫ b') (by
      rw [Category.assoc, hBase]
      exact w.w)
  have he : schemeComplexPoints.map i z =
      schemeComplexPoints.map π' (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD) w) := by
    apply Over.OverMorphism.ext
    change (w.left ≫ u ≫ b') ≫ i.left = (w.left ≫ (k h₀ h₁ hA hdet D hD).left) ≫ π'.left
    simpa only [Category.assoc] using congrArg (w.left ≫ ·) hp
  intro hNot
  change (witnessFiniteAmbientAnalyticPatch (schemeComplexPoints.map π'
    (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD) w))).val ∉ Set.range witnessInclusion at hNot
  exact hNot ((witnessFiniteAffineDivisorInclusion_range _).mp ⟨z, he⟩)

private theorem cubic_point_off_centers_in_strictImage
    (x : X h₀ h₁ hA hdet D hD)
    (hx : ρ h₀ h₁ hA hdet D hD x ∉ ambientComplement)
    (hN : ρ h₀ h₁ hA hdet D hD x ∉ Set.range compactWitnessAmbientSingularPoint) :
    x ∈ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD)) := by
  let π' := π h₀ h₁ hA hdet D hD
  let y := schemeComplexPoints.map π' x
  change ¬ (witnessFiniteAmbientAnalyticPatch y).val ∉ Set.range witnessInclusion at hx
  obtain ⟨z, hz⟩ := (witnessFiniteAffineDivisorInclusion_range y).mpr (Classical.not_not.mp hx)
  have hxy : x.left ≫ π'.left = z.left ≫ i.left := (congrArg Over.Hom.left hz).symm
  let t : Spec (.of ℂ) ⟶ T h₀ h₁ hA hdet D hD := pullback.lift x.left z.left hxy
  have ht : t ≫ a h₀ h₁ hA hdet D hD = x.left := pullback.lift_fst _ _ _
  let V := regularPullback h₀ h₁ hA hdet D hD
  have htV : Set.range t ⊆ Set.range V.ι := by
    rintro _ ⟨s, rfl⟩
    have hs : s = witnessComplexBasePoint := Subsingleton.elim _ _
    subst s
    have hOut := (witnessFiniteAmbientAnalyticPatch_outside_iff y).mpr hN
    refine ⟨⟨t witnessComplexBasePoint, ?_⟩, rfl⟩
    change witnessFiniteAffineEmbedding (π'.left ((t ≫ a h₀ h₁ hA hdet D hD) witnessComplexBasePoint)) ∈
      witnessModelOutside
    rw [ht]
    exact hOut
  let t' := IsOpenImmersion.lift V.ι t htV
  have ht' : t' ≫ f h₀ h₁ hA hdet D hD = x.left := by
    change t' ≫ V.ι ≫ a h₀ h₁ hA hdet D hD = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, ht]
  let q := t' ≫ (f h₀ h₁ hA hdet D hD).toImage
  have hq : q ≫ (k h₀ h₁ hA hdet D hD).left = x.left := by
    change (t' ≫ (f h₀ h₁ hA hdet D hD).toImage) ≫ (f h₀ h₁ hA hdet D hD).imageι = _
    rw [Category.assoc, Scheme.Hom.toImage_imageι]
    exact ht'
  let z' : schemeComplexPoints (witnessFiniteAlgebraicStrictTransform h₀ h₁ hA hdet D hD) :=
    Over.homMk q (by
      rw [← (k h₀ h₁ hA hdet D hD).w, ← Category.assoc, hq]
      exact x.w)
  exact ⟨z', Over.OverMorphism.ext hq⟩

/-- The analytic complement of the algebraic strict transform. -/
def witnessFiniteAlgebraicStrictComplement : Opens (X h₀ h₁ hA hdet D hD) := by
  let : IsClosedImmersion (k h₀ h₁ hA hdet D hD).left := inferInstanceAs
    (IsClosedImmersion (f h₀ h₁ hA hdet D hD).imageι)
  exact ⟨(Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD)))ᶜ,
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion _).isClosed_range.isOpen_compl⟩

private abbrev B := witnessFiniteAlgebraicStrictComplement h₀ h₁ hA hdet D hD
private abbrev Q := ModuleCat.of ℚ ℚ

theorem witnessFiniteAlgebraicStrictComplement_subset :
    ρ h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop) ⊆
      (B h₀ h₁ hA hdet D hD : Set (X h₀ h₁ hA hdet D hD)) :=
  fun x hx h => from_strictImage_projects_to_cubic h₀ h₁ hA hdet D hD x h hx

/-- The relative lift on genuine complex points of the affine modification
has support in the analytification of the algebraic strict transform. -/
theorem witnessFiniteAlgebraicStrict_relative_lift (x : compactWitnessIH4) :
    let ρ₀ := ρ h₀ h₁ hA hdet D hD
    let X₀ := X h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    ∃ y : relativeSingularCohomology Q X₀ B₀ 6,
      relativeSingularCohomologyMap Q (𝟙 X₀)
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := B₀)
        (fun _ hy => witnessFiniteAlgebraicStrictComplement_subset h₀ h₁ hA hdet D hD hy) 6 y =
      relativeSingularCohomologyMap Q ρ₀
        (A := ρ₀ ⁻¹' (ambientComplement : Set ambientTop)) (B := ambientComplement)
        (fun _ hy => hy) 6 (CubicIntrinsicIHRelativeDeck.compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  apply compactIntrinsicIH4_relative_lift_to_modification
  intro y hy hZ
  by_contra h
  exact hy (cubic_point_off_centers_in_strictImage h₀ h₁ hA hdet D hD y hZ
    (fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩))

#print axioms witnessFiniteAlgebraicStrict_relative_lift

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient

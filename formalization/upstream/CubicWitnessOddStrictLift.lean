import MumfordUpstream.CubicWitnessGlobalStrictLift
import MumfordUpstream.CubicWitnessModificationSign
import MumfordUpstream.CubicCompactDivisorSignScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The genuine compact modification and its strict transform carry the
covering involution, so the supported rational lift restricts to the odd
fourth intersection cohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicAmbientTopology CubicProjectiveTopology CubicResolutionPunctureLift
open CubicIntrinsicIHRelativeDeck RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev π := witnessCompactModificationProjection h₀ h₁ hA hdet D hD
private abbrev X := TopCat.of (schemeComplexPoints (Y h₀ h₁ hA hdet D hD))
private abbrev B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD
private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev k := witnessGlobalStrictInclusion h₀ h₁ hA hdet D hD
private abbrev a := witnessCompactModificationInvolution h₀ h₁ hA hdet D hD
private abbrev d := cubicDivisorToAmbient witnessCoefficients

def witnessCompactModificationSignOver : Y h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  Over.homMk (a h₀ h₁ hA hdet D hD).global (by
    change (a h₀ h₁ hA hdet D hD).global ≫ (M h₀ h₁ hA hdet D hD).toBase ≫
      compactAmbientSchemeOver.hom = _
    rw [← Category.assoc, (a h₀ h₁ hA hdet D hD).global_over, Category.assoc]
    exact congrArg ((M h₀ h₁ hA hdet D hD).toBase ≫ ·) cubicAmbientSignOver.w)

private abbrev g := witnessCompactModificationSignOver h₀ h₁ hA hdet D hD

def witnessCompactModificationBettiSign : X h₀ h₁ hA hdet D hD ⟶ X h₀ h₁ hA hdet D hD :=
  TopCat.ofHom ⟨schemeComplexPoints.map (g h₀ h₁ hA hdet D hD),
    schemeComplexPoints.continuous_map _⟩

private abbrev δ := witnessCompactModificationBettiSign h₀ h₁ hA hdet D hD
private abbrev ε : ambientTop ⟶ ambientTop := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom

private theorem bettiSign_sq :
    δ h₀ h₁ hA hdet D hD ≫ δ h₀ h₁ hA hdet D hD = 𝟙 _ := by
  apply TopCat.ext
  intro x
  apply Over.OverMorphism.ext
  change (x.left ≫ (a h₀ h₁ hA hdet D hD).global) ≫ (a h₀ h₁ hA hdet D hD).global = x.left
  rw [Category.assoc, (a h₀ h₁ hA hdet D hD).global_sq]
  exact Category.comp_id x.left

private theorem bettiSign_over :
    δ h₀ h₁ hA hdet D hD ≫ ρ h₀ h₁ hA hdet D hD = ρ h₀ h₁ hA hdet D hD ≫ ε := by
  apply TopCat.ext
  intro x
  apply compactAmbientPointHomeomorph.injective
  change compactAmbientPointHomeomorph
    (compactAmbientPointHomeomorph.symm (schemeComplexPoints.map (π h₀ h₁ hA hdet D hD)
      (schemeComplexPoints.map (g h₀ h₁ hA hdet D hD) x))) =
    compactAmbientPointHomeomorph (ambientSignHomeomorphism (ρ h₀ h₁ hA hdet D hD x))
  rw [Homeomorph.apply_symm_apply, compactAmbientPointHomeomorph_equivariant]
  change _ = schemeComplexPoints.map cubicAmbientSignOver
    (compactAmbientPointHomeomorph (compactAmbientPointHomeomorph.symm
      (schemeComplexPoints.map (π h₀ h₁ hA hdet D hD) x)))
  rw [Homeomorph.apply_symm_apply]
  apply Over.OverMorphism.ext
  change (x.left ≫ (a h₀ h₁ hA hdet D hD).global) ≫ (M h₀ h₁ hA hdet D hD).toBase =
    (x.left ≫ (M h₀ h₁ hA hdet D hD).toBase) ≫ cubicAmbientSign
  rw [Category.assoc, (a h₀ h₁ hA hdet D hD).global_over, Category.assoc]
  rfl

private theorem strictSign_factor :
    ∃ f : witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶
        witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      f ≫ witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD =
        witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫ (a h₀ h₁ hA hdet D hD).global := by
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let s := (a h₀ h₁ hA hdet D hD).global
  let c := cubicDivisorSign witnessCoefficients
  let p := pullback.fst m d
  let q := pullback.snd m d
  have hpq : p ≫ m = q ≫ d := pullback.condition
  have hc : (p ≫ s) ≫ m = (q ≫ c) ≫ d := by
    rw [Category.assoc, (a h₀ h₁ hA hdet D hD).global_over, ← Category.assoc, hpq,
      Category.assoc]
    change q ≫ d ≫ cubicAmbientSign = (q ≫ c) ≫ d
    have hC : c ≫ d = d ≫ cubicAmbientSign := cubicDivisorSign_inclusion witnessCoefficients
    rw [← hC, ← Category.assoc]
  let t := pullback.lift (p ≫ s) (q ≫ c) hc
  have ht : t ≫ p = p ≫ s := pullback.lift_fst _ _ _
  let V := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD
  have hv : Set.range (V.ι ≫ t) ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    have htw : t (V.ι w) ∈ V := by
      change m (p (t (V.ι w))) ∈ witnessModelOutside
      have hw₁ : p (t (V.ι w)) = s (p (V.ι w)) := congrArg (fun u => u (V.ι w)) ht
      have hw₂ : m (s (p (V.ι w))) = cubicAmbientSign (m (p (V.ι w))) :=
        congrArg (fun u => u (p (V.ι w))) (a h₀ h₁ hA hdet D hD).global_over
      rw [hw₁,hw₂]
      exact cubicAmbientSign_outside w.property
    exact ⟨⟨t (V.ι w), htw⟩, rfl⟩
  let u := IsOpenImmersion.lift V.ι (V.ι ≫ t) hv
  let f := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
  have hu : u ≫ f = f ≫ s := by
    change u ≫ V.ι ≫ p = (V.ι ≫ p) ≫ s
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, ht, Category.assoc]
  have hK : f.ker ≤ (f ≫ s).ker := hu ▸ u.le_ker_comp f
  have h : (f.imageι).ker ≤ (f.imageι ≫ s).ker := by
    have hi : (f.imageι).ker = f.ker := Scheme.IdealSheafData.ker_subschemeι _
    rw [Scheme.Hom.ker_comp, hi, ← Scheme.Hom.ker_comp]
    exact hK
  exact ⟨IsClosedImmersion.lift f.imageι (f.imageι ≫ s) h, IsClosedImmersion.lift_fac _ _ _⟩

private abbrev O := (ambientComplement : Set ambientTop)

private theorem bettiSign_mapsTo_inverse :
    Set.MapsTo (δ h₀ h₁ hA hdet D hD) ((ρ h₀ h₁ hA hdet D hD) ⁻¹' O)
      ((ρ h₀ h₁ hA hdet D hD) ⁻¹' O) := by
  intro x hx
  have h := congrArg (fun f => f x) (bettiSign_over h₀ h₁ hA hdet D hD)
  change ρ h₀ h₁ hA hdet D hD (δ h₀ h₁ hA hdet D hD x) =
    ambientSignHomeomorphism (ρ h₀ h₁ hA hdet D hD x) at h
  change ρ h₀ h₁ hA hdet D hD (δ h₀ h₁ hA hdet D hD x) ∈ O
  rw [h]
  exact (ambientComplementSignHomeomorphism ⟨_,hx⟩).property

private theorem bettiSign_mapsTo_complement :
    Set.MapsTo (δ h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD : Set (X h₀ h₁ hA hdet D hD))
      (B h₀ h₁ hA hdet D hD) := by
  intro x hx h
  apply hx
  obtain ⟨u, hu⟩ := strictSign_factor h₀ h₁ hA hdet D hD
  let i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  let hd := (a h₀ h₁ hA hdet D hD).global
  change δ h₀ h₁ hA hdet D hD x ∈ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD)) at h
  change x ∈ Set.range (schemeComplexPoints.map (k h₀ h₁ hA hdet D hD))
  rw [schemeComplexPoints_range_closedImmersion] at h ⊢
  obtain ⟨z,hz⟩ := h
  change i z = hd (schemeComplexPoints.underlying x) at hz
  change schemeComplexPoints.underlying x ∈ Set.range i
  refine ⟨u z, ?_⟩
  have hδ : hd (hd (schemeComplexPoints.underlying x)) = schemeComplexPoints.underlying x :=
    congrArg (fun f => f (schemeComplexPoints.underlying x)) (a h₀ h₁ hA hdet D hD).global_sq
  exact (congrArg (fun f => f z) hu).trans ((congrArg hd hz).trans hδ)

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The proper algebraic modification supports an odd degree-six lift
of every odd rational fourth intersection class of the compact witness. -/
theorem witnessGlobalAlgebraicStrict_relative_odd_lift (x : compactWitnessIH4)
    (hx : compactWitnessSignIH4 x = -x) :
    let ρ₀ := ρ h₀ h₁ hA hdet D hD
    let X₀ := X h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    ∃ y : relativeSingularCohomology Q X₀ B₀ 6,
      relativeSingularCohomologyMap Q (δ h₀ h₁ hA hdet D hD)
        (bettiSign_mapsTo_complement h₀ h₁ hA hdet D hD) 6 y = -y ∧
      relativeSingularCohomologyMap Q (𝟙 X₀) (A := ρ₀ ⁻¹' O) (B := B₀)
        (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6 y =
      relativeSingularCohomologyMap Q ρ₀ (A := ρ₀ ⁻¹' O) (B := O)
        (fun _ hy => hy) 6 (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  let l := ρ h₀ h₁ hA hdet D hD
  let t := δ h₀ h₁ hA hdet D hD
  let a := (compactIntrinsicIH4RelativeGermKernelEquiv x).val
  apply compactIntrinsicIH4_relative_odd_lift_to_modification l _
    (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy)
    (compactProjection_exceptional h₀ h₁ hA hdet D hD) t
    (bettiSign_sq h₀ h₁ hA hdet D hD) (bettiSign_mapsTo_inverse h₀ h₁ hA hdet D hD)
    (bettiSign_mapsTo_complement h₀ h₁ hA hdet D hD) x
  let hε : Set.MapsTo ε O O := fun z hz => (ambientComplementSignHomeomorphism ⟨z,hz⟩).property
  have hsign : relativeSingularCohomologyMap Q ε hε 6 a = -a := by
    have h := (compactIntrinsicIH4RelativeGermKernelEquiv_deck x).symm
    rw [hx, map_neg] at h
    exact h
  let P := relativeSingularCohomologyMap Q l (A := l ⁻¹' O) (B := O) (fun _ hy => hy) 6
  let T := relativeSingularCohomologyMap Q t (bettiSign_mapsTo_inverse h₀ h₁ hA hdet D hD) 6
  let S := relativeSingularCohomologyMap Q ε hε 6
  have h : P ≫ T = S ≫ P := by
    unfold P T S
    rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    exact relativeMap_congr (bettiSign_over h₀ h₁ hA hdet D hD) _ _ _
  change T (P a) = -P a
  calc
    _ = P (S a) := ConcreteCategory.congr_hom h a
    _ = _ := by change P (relativeSingularCohomologyMap Q ε hε 6 a) = _; rw [hsign, map_neg]

#print axioms witnessGlobalAlgebraicStrict_relative_odd_lift

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient

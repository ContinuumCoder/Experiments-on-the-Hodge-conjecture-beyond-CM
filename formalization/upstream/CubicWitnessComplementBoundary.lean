import MumfordUpstream.CubicWitnessComplementComparison
import MumfordUpstream.CubicWitnessStrictComplement
import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicWitnessIntrinsicPoleKernel

/-! After restricting off the two exceptional fibres, the connecting
map determines the entire degree-five complement class. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAmbientTopology CubicProjectiveTopology
open CubicRegularAmbient CubicIntrinsicIHRelativeDeck CubicIntrinsicOddComplement
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y := TopCat.of (schemeComplexPoints (witnessCompactModificationOver h₀ h₁ hA hdet D hD))
private abbrev r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev A := (r h₀ h₁ hA hdet D hD) ⁻¹' O
private abbrev B := (witnessStrictAnalyticComplement h₀ h₁ hA hdet D hD : Set (Y h₀ h₁ hA hdet D hD))
private abbrev C := ModuleCat.of ℂ ℂ

private abbrev regularInclusion :=
  subspaceInclusion (Y h₀ h₁ hA hdet D hD)
    (r h₀ h₁ hA hdet D hD ⁻¹' (ambientRegularOpen : Set ambientTop))

/-- The relative boundary already detects a degree-five complement
class after restriction away from the two exceptional fibres. -/
theorem witnessModRegularBoundary_five_injective :
    let i := regularInclusion h₀ h₁ hA hdet D hD
    let Y₀ := Y h₀ h₁ hA hdet D hD
    let A₀ := A h₀ h₁ hA hdet D hD
    Function.Injective ((relativeSingularCohomologyMap C i (A := i ⁻¹' A₀) (B := A₀)
      (fun _ hx => hx) 6).hom.comp (relativeCohomologyConnecting C Y₀ A₀ 5).hom) := by
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let ρ := r h₀ h₁ hA hdet D hD
  let A₀ := A h₀ h₁ hA hdet D hD
  let T := ρ ⁻¹' (ambientRegularOpen : Set ambientTop)
  let i := subspaceInclusion Y₀ T
  let A₁ := i ⁻¹' A₀
  let q := subspaceMap i (A := A₁) (B := A₀) (fun _ hx => hx)
  let e : A₁ ≃ₜ A₀ :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, ambientComplement_le_regularOpen x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eq : TopCat.of A₁ ≅ TopCat.of A₀ := TopCat.isoOfHomeo e
  have hq : q = eq.hom := rfl
  let : IsIso q := hq ▸ inferInstanceAs (IsIso eq.hom)
  let H := Functor.singularCohomologyFunctor C 5
  have hp : Function.Injective (H.map q.op).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨f, _⟩ := exists_witnessOffCentersHomeomorph h₀ h₁ hA hdet D hD
    (ambientRegularOpen : Set ambientTop) (fun _ hx => hx)
  let F : TopCat.of T ≅ ambientRegularTop := TopCat.isoOfHomeo f
  have hT : IsZero (Basic.singularCohomology C (TopCat.of T) 5) :=
    (ambientRegularBetti_five_isZero ℂ).of_iso (H.mapIso F.op.symm)
  let δ := relativeCohomologyConnecting C (TopCat.of T) A₁ 5
  let : Mono δ := (relativeCohomology_exact_subspace C (TopCat.of T) A₁ 5).mono_g (hT.eq_zero_of_src _)
  have hδ : Function.Injective δ.hom := (ModuleCat.mono_iff_injective δ).mp inferInstance
  dsimp only
  intro u v huv
  apply hp
  apply hδ
  let M := relativeSingularCohomologyMap C i (A := A₁) (B := A₀) (fun _ hx => hx) 6
  have hN := relativeCohomologyConnecting_naturality C i (A := A₁) (B := A₀) (fun _ hx => hx) 5
  have hu := ConcreteCategory.congr_hom hN u
  have hv := ConcreteCategory.congr_hom hN v
  change M (relativeCohomologyConnecting C Y₀ A₀ 5 u) = δ (H.map q.op u) at hu
  change M (relativeCohomologyConnecting C Y₀ A₀ 5 v) = δ (H.map q.op v) at hv
  rw [← hu, ← hv]
  exact huv

/-- The connecting map on the modified ambient and the inverse image of
the actual cubic complement is injective in degree five. -/
theorem witnessModComplementConnecting_five_injective :
    Function.Injective (relativeCohomologyConnecting C (Y h₀ h₁ hA hdet D hD)
      (A h₀ h₁ hA hdet D hD) 5).hom := by
  intro u v h
  apply witnessModRegularBoundary_five_injective h₀ h₁ hA hdet D hD
  let i := regularInclusion h₀ h₁ hA hdet D hD
  let Z := A h₀ h₁ hA hdet D hD
  let M := relativeSingularCohomologyMap C i (A := i ⁻¹' Z) (B := Z) (fun _ hx => hx) 6
  exact congrArg M.hom h

/-- A complement class whose relative boundary is a strict-support lift
restricts to the pullback of the normalized intrinsic complement class. -/
theorem witnessStrictLogClass_eq_intrinsic_on_complement (x : compactWitnessOddIH4)
    (u : Basic.singularCohomology C (TopCat.of (B h₀ h₁ hA hdet D hD)) 5)
    (h : let Y₀ := Y h₀ h₁ hA hdet D hD
         let ρ := r h₀ h₁ hA hdet D hD
         let A₀ := A h₀ h₁ hA hdet D hD
         let B₀ := B h₀ h₁ hA hdet D hD
         let i := relativeSingularCohomologyMap C (𝟙 Y₀) (A := A₀) (B := B₀)
           (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy) 6
         let j := relativeSingularCohomologyMap C ρ (A := A₀) (B := O) (fun _ hy => hy) 6
         i (relativeCohomologyConnecting C Y₀ B₀ 5 u) = j (compactIntrinsicComplexIH4ToRelative x.val)) :
    let Y₀ := Y h₀ h₁ hA hdet D hD
    let ρ := r h₀ h₁ hA hdet D hD
    let A₀ := A h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    Functor.singularCohomologyPullback C
      (subspaceMap (𝟙 Y₀) (A := A₀) (B := B₀)
        (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy)) 5 u =
      Functor.singularCohomologyPullback C
        (subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)) 5
        (compactIntrinsicOddIH4ToComplement x).val := by
  intro Y₀ ρ A₀ B₀
  apply witnessModComplementConnecting_five_injective h₀ h₁ hA hdet D hD
  let hi : Set.MapsTo (𝟙 Y₀) A₀ B₀ :=
    fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy
  let hj : Set.MapsTo ρ A₀ O := fun _ hy => hy
  have hu := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C (𝟙 Y₀) hi 5) u
  have hx := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C ρ hj 5)
    (compactIntrinsicOddIH4ToComplement x).val
  simp only [ConcreteCategory.comp_apply] at hu hx
  rw [← hu, ← hx, compactIntrinsicOddIH4ToComplement_connecting]
  exact h

/-- The same comparison needs the relative boundary equality only on
the inverse image of the regular ambient open. -/
theorem witnessStrictLogClass_eq_intrinsic_of_regular_boundary (x : compactWitnessOddIH4)
    (u : Basic.singularCohomology C (TopCat.of (B h₀ h₁ hA hdet D hD)) 5)
    (h : let Y₀ := Y h₀ h₁ hA hdet D hD
         let ρ := r h₀ h₁ hA hdet D hD
         let A₀ := A h₀ h₁ hA hdet D hD
         let B₀ := B h₀ h₁ hA hdet D hD
         let i := regularInclusion h₀ h₁ hA hdet D hD
         let M := relativeSingularCohomologyMap C i (A := i ⁻¹' A₀) (B := A₀) (fun _ hx => hx) 6
         let I := relativeSingularCohomologyMap C (𝟙 Y₀) (A := A₀) (B := B₀)
           (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy) 6
         let J := relativeSingularCohomologyMap C ρ (A := A₀) (B := O) (fun _ hy => hy) 6
         M (I (relativeCohomologyConnecting C Y₀ B₀ 5 u)) =
           M (J (compactIntrinsicComplexIH4ToRelative x.val))) :
    let Y₀ := Y h₀ h₁ hA hdet D hD
    let ρ := r h₀ h₁ hA hdet D hD
    let A₀ := A h₀ h₁ hA hdet D hD
    let B₀ := B h₀ h₁ hA hdet D hD
    Functor.singularCohomologyPullback C
      (subspaceMap (𝟙 Y₀) (A := A₀) (B := B₀)
        (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy)) 5 u =
      Functor.singularCohomologyPullback C
        (subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)) 5
        (compactIntrinsicOddIH4ToComplement x).val := by
  intro Y₀ ρ A₀ B₀
  apply witnessModRegularBoundary_five_injective h₀ h₁ hA hdet D hD
  let hi : Set.MapsTo (𝟙 Y₀) A₀ B₀ :=
    fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy
  let hj : Set.MapsTo ρ A₀ O := fun _ hy => hy
  have hu := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C (𝟙 Y₀) hi 5) u
  have hx := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C ρ hj 5)
    (compactIntrinsicOddIH4ToComplement x).val
  simp only [ConcreteCategory.comp_apply] at hu hx
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← hu,← hx,compactIntrinsicOddIH4ToComplement_connecting]
  exact h

/-- Agreement on the common complement suffices to apply the two
point-germ calculation. The nonzero scalar allows the residue map to use
the algebraic normalization rather than the positive meridian. -/
theorem witnessIntrinsicOdd_mem_pole_range_of_common_scaled_complement (x : compactWitnessOddIH4)
    (v : WitnessPoleHypercohomology5)
    (c : ℂ) (hc : c ≠ 0)
    (h : let ρ := r h₀ h₁ hA hdet D hD
      let A₀ := A h₀ h₁ hA hdet D hD
      let k := subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)
      Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v) =
        c • Functor.singularCohomologyPullback C k 5 (compactIntrinsicOddIH4ToComplement x).val) :
    (compactIntrinsicOddIH4ToComplement x).val ∈ ambientPoleToComplementBetti.hom.range := by
  let ρ := r h₀ h₁ hA hdet D hD
  let A₀ := A h₀ h₁ hA hdet D hD
  let k := subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)
  obtain ⟨e, he⟩ := exists_witnessComplementHomeomorph h₀ h₁ hA hdet D hD
  let iso : TopCat.of A₀ ≅ TopCat.of O := TopCat.isoOfHomeo e
  have hk : k = iso.hom := by
    ext q
    exact (he q).symm
  let : IsIso k := hk ▸ inferInstanceAs (IsIso iso.hom)
  let H := Functor.singularCohomologyFunctor C 5
  have hinj : Function.Injective (H.map k.op).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨c⁻¹ • v,hinj ?_⟩
  change Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti (c⁻¹ • v)) =
    Functor.singularCohomologyPullback C k 5 (compactIntrinsicOddIH4ToComplement x).val
  rw [map_smul,map_smul,h,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem witnessOddIH_eq_zero_of_common_complement (x : compactWitnessOddIH4)
    (v : WitnessPoleHypercohomology5)
    (h : let ρ := r h₀ h₁ hA hdet D hD
      let A₀ := A h₀ h₁ hA hdet D hD
      let k := subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)
      Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v) =
        Functor.singularCohomologyPullback C k 5 (compactIntrinsicOddIH4ToComplement x).val) : x = 0 := by
  obtain ⟨w,hw⟩ := witnessIntrinsicOdd_mem_pole_range_of_common_scaled_complement h₀ h₁ hA hdet D hD
    x v 1 one_ne_zero (by simpa only [one_smul] using h)
  have hrel : ambientPoleToRelativeBetti w = compactIntrinsicComplexIH4ToRelative x.val :=
    (compactIntrinsicOddIH4ToComplement_lift_iff x w).mp hw
  have hz : compactIntrinsicComplexIH4ToRelative x.val ∈
      compactWitnessOddIH4.map compactIntrinsicComplexIH4ToRelative ⊓ ambientPoleToRelativeBetti.hom.range :=
    ⟨⟨x.val, x.property, rfl⟩, ⟨w, hrel⟩⟩
  apply Subtype.ext
  apply compactIntrinsicComplexIH4ToRelative_injective
  rw [compactIntrinsicOddIH4_pole_range_inter_eq_bot] at hz
  exact ((Submodule.mem_bot ℂ).mp hz).trans compactIntrinsicComplexIH4ToRelative.map_zero.symm

/-- A residue comparison on the common regular pair, with its explicit
normalization factor, is enough to realize the entire intrinsic class. -/
theorem witnessIntrinsicOdd_mem_pole_range_of_regular_residue (x : compactWitnessOddIH4)
    (u : Basic.singularCohomology C (TopCat.of (B h₀ h₁ hA hdet D hD)) 5)
    (v : WitnessPoleHypercohomology5) (c : ℂ) (hc : c ≠ 0)
    (hBoundary : let Y₀ := Y h₀ h₁ hA hdet D hD
         let ρ := r h₀ h₁ hA hdet D hD
         let A₀ := A h₀ h₁ hA hdet D hD
         let B₀ := B h₀ h₁ hA hdet D hD
         let i := regularInclusion h₀ h₁ hA hdet D hD
         let M := relativeSingularCohomologyMap C i (A := i ⁻¹' A₀) (B := A₀) (fun _ hy => hy) 6
         let I := relativeSingularCohomologyMap C (𝟙 Y₀) (A := A₀) (B := B₀)
           (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy) 6
         let J := relativeSingularCohomologyMap C ρ (A := A₀) (B := O) (fun _ hy => hy) 6
         M (I (relativeCohomologyConnecting C Y₀ B₀ 5 u)) =
           c • M (J (compactIntrinsicComplexIH4ToRelative x.val)))
    (hPole : let Y₀ := Y h₀ h₁ hA hdet D hD
      let ρ := r h₀ h₁ hA hdet D hD
      let A₀ := A h₀ h₁ hA hdet D hD
      let B₀ := B h₀ h₁ hA hdet D hD
      Functor.singularCohomologyPullback C
        (subspaceMap (𝟙 Y₀) (A := A₀) (B := B₀)
          (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy)) 5 u =
        Functor.singularCohomologyPullback C
          (subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)) 5
          (ambientPoleToComplementBetti v)) :
    (compactIntrinsicOddIH4ToComplement x).val ∈ ambientPoleToComplementBetti.hom.range := by
  refine witnessIntrinsicOdd_mem_pole_range_of_common_scaled_complement h₀ h₁ hA hdet D hD x v c hc ?_
  have hu := witnessStrictLogClass_eq_intrinsic_of_regular_boundary h₀ h₁ hA hdet D hD x (c⁻¹ • u)
    (by simp only [map_smul,hBoundary,smul_smul,inv_mul_cancel₀ hc,one_smul])
  have hs := congrArg (c • ·) hu
  rw [map_smul,smul_smul,mul_inv_cancel₀ hc,one_smul] at hs
  exact hPole.symm.trans hs

/-- A class of the modified complement whose restriction comes from a
global constrained pole and whose boundary is the intrinsic lift
certifies that the odd intersection class itself vanishes. -/
theorem witnessOddIH_eq_zero_of_modified_log_class (x : compactWitnessOddIH4)
    (u : Basic.singularCohomology C (TopCat.of (B h₀ h₁ hA hdet D hD)) 5)
    (v : WitnessPoleHypercohomology5)
    (hBoundary : let Y₀ := Y h₀ h₁ hA hdet D hD
      let ρ := r h₀ h₁ hA hdet D hD
      let A₀ := A h₀ h₁ hA hdet D hD
      let B₀ := B h₀ h₁ hA hdet D hD
      relativeSingularCohomologyMap C (𝟙 Y₀) (A := A₀) (B := B₀)
        (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy) 6
        (relativeCohomologyConnecting C Y₀ B₀ 5 u) =
        relativeSingularCohomologyMap C ρ (A := A₀) (B := O) (fun _ hy => hy) 6
          (compactIntrinsicComplexIH4ToRelative x.val))
    (hPole : let Y₀ := Y h₀ h₁ hA hdet D hD
      let ρ := r h₀ h₁ hA hdet D hD
      let A₀ := A h₀ h₁ hA hdet D hD
      let B₀ := B h₀ h₁ hA hdet D hD
      Functor.singularCohomologyPullback C
        (subspaceMap (𝟙 Y₀) (A := A₀) (B := B₀)
          (fun _ hy => witnessProjection_mem_strictComplement h₀ h₁ hA hdet D hD hy)) 5 u =
        Functor.singularCohomologyPullback C
          (subspaceMap ρ (A := A₀) (B := O) (fun _ hy => hy)) 5
          (ambientPoleToComplementBetti v)) :
    x = 0 := by
  have hu := witnessStrictLogClass_eq_intrinsic_on_complement h₀ h₁ hA hdet D hD x u hBoundary
  exact witnessOddIH_eq_zero_of_common_complement h₀ h₁ hA hdet D hD x v (hPole.symm.trans hu)

#print axioms witnessModComplementConnecting_five_injective
#print axioms witnessStrictLogClass_eq_intrinsic_of_regular_boundary
#print axioms witnessStrictLogClass_eq_intrinsic_on_complement
#print axioms witnessIntrinsicOdd_mem_pole_range_of_common_scaled_complement
#print axioms witnessIntrinsicOdd_mem_pole_range_of_regular_residue
#print axioms witnessOddIH_eq_zero_of_common_complement
#print axioms witnessOddIH_eq_zero_of_modified_log_class

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

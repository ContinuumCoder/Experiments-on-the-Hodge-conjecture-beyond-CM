import MumfordUpstream.CubicRelativeGermVanishing
import MumfordUpstream.CubicRegularAmbientBetti
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

/-! A relative class supported on a compact subset of the regular cubic
has zero germs at the original singular points. -/

namespace MumfordUpstream.CubicRelativeGermVanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CubicAmbientTopology CubicAmbientSeparation CubicRegularAmbient
open CubicDivisorLocalOrientation CubicProjectiveTopology CubicRelativePointSigns
open RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev X := ambientTop
private abbrev O := (ambientComplement : Set X)

private theorem relativePullback_zero_of_range {Y T : TopCat.{0}} {A : Set Y} {B : Set T}
    (f : Y ⟶ T) (h : Set.MapsTo f A B) (hf : ∀ y, f y ∈ B) (n : ℕ) :
    relativeSingularCohomologyMap Q f h n = 0 := by
  let g : Y ⟶ TopCat.of B := TopCat.ofHom ⟨fun y => ⟨f y, hf y⟩,
    f.hom.continuous.subtype_mk hf⟩
  have hg : g ≫ subspaceInclusion T B = f := by
    ext y
    rfl
  have hc : relativeSingularCochainsMap Q f h = 0 := by
    apply (cancel_mono (relativeCochainInclusion Q Y A)).mp
    rw [zero_comp, relativeCochainInclusion_naturality, ← hg,
      Functor.singularPullback_comp, ← Category.assoc]
    change (relativeCochainInclusion Q T B ≫ subspaceCochainRestriction Q T B) ≫ _ = _
    rw [relativeCochainInclusion_restriction, zero_comp]
  change HomologicalComplex.homologyMap (relativeSingularCochainsMap Q f h) n = 0
  rw [hc, HomologicalComplex.homologyMap_zero]

/-- A global class lifted from support disjoint from one singular point
has zero relative Betti germ there. -/
theorem compactRelativePointGerm_zero_of_support (B : Opens X) (hO : O ⊆ B)
    (i : Fin 2) (hi : compactWitnessAmbientSingularPoint i ∈ B) (n : ℕ)
    (x : relativeSingularCohomology Q X (B : Set X) n) :
    compactRelativePointGerm i n
      (relativeSingularCohomologyMap Q (𝟙 X) (A := O) (B := (B : Set X))
        (fun _ hx => hO hx) n x) = 0 := by
  let e : B ⟶ (⊤ : Opens X) := homOfLE le_top
  let f := (Opens.toTopCat X).map e
  let j := (Opens.inclusionTopIso X).hom
  let P := relativeCohomologyPresheaf Q X O n
  let F := ambientDivisorCohomologySheaf n
  let U := divisorSheafificationUnit n
  let z := relativeCohomologyPresheafTopIso Q X O n
  let s := relativeSingularCohomologyMap Q (𝟙 X) (A := O) (B := (B : Set X))
    (fun _ hx => hO hx) n
  have hz : (s ≫ z.inv) ≫ P.map e.op = 0 := by
    change (s ≫ relativeSingularCohomologyMap Q j
      (A := relativeOpenSubspace O ⊤) (B := O) (fun _ hx => hx) n) ≫
        relativeSingularCohomologyMap Q f (fun _ hx => hx) n = _
    rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    exact relativePullback_zero_of_range (Y := TopCat.of B) (f ≫ j ≫ 𝟙 X) _
      (fun y => y.property) n
  have hU : P.map e.op ≫ U.app (op B) =
      U.app (op ⊤) ≫ F.presheaf.map e.op := U.naturality e.op
  have hG := F.presheaf.germ_res e (compactWitnessAmbientSingularPoint i) hi
  have h : s ≫ compactRelativePointGerm i n = 0 := by
    change s ≫ (z.inv ≫ U.app (op ⊤)) ≫
      F.presheaf.germ ⊤ (compactWitnessAmbientSingularPoint i) (by trivial) = 0
    rw [← hG]
    simp only [Category.assoc]
    rw [← reassoc_of% hU]
    simp only [← Category.assoc, hz, zero_comp]
  exact (ConcreteCategory.congr_hom h x).trans rfl

theorem compactRelativeSixClass_zero_of_support (B : Opens X) (hO : O ⊆ B)
    (hB : ∀ i : Fin 2, compactWitnessAmbientSingularPoint i ∈ B)
    (x : relativeSingularCohomology Q X (B : Set X) 6) :
    globalRelativeClass 6
      (relativeSingularCohomologyMap Q (𝟙 X) (A := O) (B := (B : Set X))
        (fun _ hx => hO hx) 6 x) = 0 :=
  (compactRelativeSixClass_zero_iff_points _).mpr fun i =>
    compactRelativePointGerm_zero_of_support B hO i (hB i) 6 x

/-- Actual compact-support excision extends a class in the punctured
ambient with compact support on its regular cubic, preserving the
same relative restriction and giving zero at both singular germs. -/
theorem compactRelativeSixClass_zero_of_regular_compact_support (K : Set X) (hK : IsCompact K)
    (hKU : K ⊆ (ambientRegularOpen : Set X)) (hKO : K ⊆ Oᶜ)
    (x : relativeSingularCohomology Q X O 6)
    (y : relativeSingularCohomology Q ambientRegularTop
      (ambientRegularOpen.inclusion' ⁻¹' Kᶜ) 6)
    (hy : relativeSingularCohomologyMap Q (𝟙 ambientRegularTop)
      (A := ambientRegularOpen.inclusion' ⁻¹' O)
      (B := ambientRegularOpen.inclusion' ⁻¹' Kᶜ)
      (fun _ hy h => hKO h hy) 6 y =
      relativeSingularCohomologyMap Q ambientRegularOpen.inclusion'
        (A := ambientRegularOpen.inclusion' ⁻¹' O) (B := O) (fun _ hx => hx) 6 x) :
    globalRelativeClass 6 x = 0 := by
  let : T2Space X := compactAmbient_t2Space
  let j := ambientRegularOpen.inclusion'
  let ex := compactSupportExcisionCohomologyIso X (ambientRegularOpen : Set X) K
    hK ambientRegularOpen.isOpen hKU 6
  let B : Opens X := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  let s := relativeSingularCohomologyMap Q (𝟙 X) (A := O) (B := (B : Set X))
    (fun _ hx h => hKO h hx) 6
  let r := relativeSingularCohomologyMap Q j (A := j ⁻¹' O) (B := O) (fun _ hx => hx) 6
  let t := relativeSingularCohomologyMap Q (𝟙 ambientRegularTop)
    (A := j ⁻¹' O) (B := j ⁻¹' Kᶜ) (fun _ hx h => hKO h hx) 6
  have he : ex.hom ≫ t = s ≫ r := by
    change relativeSingularCohomologyMap Q j (A := j ⁻¹' Kᶜ) (B := Kᶜ)
      (fun _ hx => hx) 6 ≫ t = _
    dsimp only [t, s, r]
    rw [relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    apply relativeMap_congr
    simp
  have hh : r (s (ex.inv y)) = r x := by
    have h := ConcreteCategory.congr_hom he (ex.inv y)
    change t (ex.hom (ex.inv y)) = r (s (ex.inv y)) at h
    rw [Iso.inv_hom_id_apply] at h
    exact h.symm.trans hy
  have : IsIso r := ambientCubicRelativeRestriction_isIso ℚ 6 (by decide)
  have hx : s (ex.inv y) = x := (ConcreteCategory.bijective_of_isIso r).injective hh
  rw [← hx]
  refine compactRelativeSixClass_zero_of_support B (fun _ hx h => hKO h hx) ?_ (ex.inv y)
  intro i hi
  have hi' : compactWitnessSingularPoint i ∈ compactWitnessPoints := by
    fin_cases i <;> simp [compactWitnessSingularPoint, compactWitnessPoints]
  exact hKU hi ⟨compactWitnessSingularPoint i, hi', rfl⟩

#print axioms compactRelativePointGerm_zero_of_support
#print axioms compactRelativeSixClass_zero_of_support
#print axioms compactRelativeSixClass_zero_of_regular_compact_support

end
end MumfordUpstream.CubicRelativeGermVanishing

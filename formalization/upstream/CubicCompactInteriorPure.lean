import MumfordUpstream.CubicResolvedIntersectionHodge
import MumfordUpstream.ProjectiveOpenInteriorHodge
import MumfordUpstream.PureHodgeInteriorImage

/-! The pure projective model of interior cohomology on the regular cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open MumfordUpstream.CompactWeightFourQuotient
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := movingCubicRegularOver q hJ
private abbrev J := (cubicIH4ToAlgebraicRegularBetti q hJ).hom

theorem cubicIH4ToAlgebraicRegularBetti_range_eq_compactInterior (W : Variety)
    (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left] :
    (J q hJ).range = (openInteriorSubspace W u).map (schemeBettiMap Q 4 u).hom := by
  rw [← LinearMap.range_comp, cubicIH4ToAlgebraicRegularBetti_range]
  exact (congrArg (fun f => f.hom.range) (projectiveOpenInteriorExtension_restrict W u 4)).symm

/-- The intrinsic intersection group is the image of the compact support
extension of the regular open, followed by ordinary restriction. -/
def cubicCompactInteriorEquiv (W : Variety) (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left] :
    cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ]
      (openInteriorSubspace W u).map (schemeBettiMap Q 4 u).hom := by
  let E := (openInteriorSubspace W u).map (schemeBettiMap Q 4 u).hom
  have hE : (J q hJ).range = E := cubicIH4ToAlgebraicRegularBetti_range_eq_compactInterior q hJ W u
  let f := (J q hJ).codRestrict E fun x => by
    rw [← hE]
    exact LinearMap.mem_range_self (J q hJ) x
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    exact cubicIH4ToAlgebraicRegularBetti_injective q hJ (congrArg Subtype.val he)
  · intro y
    have hy : y.val ∈ (J q hJ).range := hE.symm ▸ y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

/-- The graded pieces on the interior image are the intersections of
the projective restriction pieces with the intrinsic Betti image. -/
def CubicInteriorHodgeRealization (W : Variety) (u : U q hJ ⟶ W.toOver)
    (G : Pure (cubicFamilyIntersectionCohomology q 4) 4) : Prop :=
  ∀ i : ℕ × ℕ, (G.piece i.1 i.2).map ((J q hJ).baseChange ℂ) =
    compactWeightFourPiece W u i ⊓ ((J q hJ).baseChange ℂ).range

/-- The pure structure obtained from the actual compact support image
on a smooth projective model admits rational diagonal Hodge lifts. -/
theorem exists_cubicCompactInteriorPure (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (W : Variety) (hW : W.complexDimension = 4) (u : U q hJ ⟶ W.toOver)
    [Nonempty (U q hJ).left] [IsOpenImmersion u.left]
    (P : PurePolarization (projectiveBettiPure W 4 (by decide))) :
    ∃ G : Pure (cubicFamilyIntersectionCohomology q 4) 4,
      CubicInteriorHodgeRealization q hJ W u G ∧
      (G.hodgeClasses 2).map (J q hJ) ≤
        (W.rationalHodgeClasses 2).map (schemeBettiMap Q 4 u).hom := by
  let H := projectiveBettiPure W 4 (by decide)
  let r : W.rationalCohomology 4 →ₗ[ℚ] schemeBetti Q (U q hJ) 4 := (schemeBettiMap Q 4 u).hom
  let E : Submodule ℚ (W.rationalCohomology 4) := openInteriorSubspace W u
  let I := E.map r
  obtain ⟨G,hG,hLift⟩ := exists_projectiveOpenInteriorPure localization W hW u P
  let e := cubicCompactInteriorEquiv q hJ W u
  let eC := complexifyEquiv e
  have he : I.subtype.comp e.toLinearMap = J q hJ := rfl
  have heC : (I.subtype.baseChange ℂ).comp eC.toLinearMap = (J q hJ).baseChange ℂ := by
    change (I.subtype.baseChange ℂ).comp (e.toLinearMap.baseChange ℂ) = _
    rw [← LinearMap.baseChange_comp,he]
  have hRange : (I.subtype.baseChange ℂ).range = ((J q hJ).baseChange ℂ).range := by
    rw [← heC,LinearMap.range_comp,LinearMap.range_eq_top.mpr eC.surjective,Submodule.map_top]
  refine ⟨pullbackPure e G, ?_, ?_⟩
  · intro i
    change ((G.piece i.1 i.2).comap eC.toLinearMap).map ((J q hJ).baseChange ℂ) =
      (H.piece i.1 i.2).map (r.baseChange ℂ) ⊓ ((J q hJ).baseChange ℂ).range
    rw [← heC,Submodule.map_comp,Submodule.map_comap_eq_of_surjective eC.surjective, hG i]
    rw [heC, hRange]
  · rw [← projectiveBettiPure_hodgeClasses_two W]
    rintro _ ⟨a,ha,rfl⟩
    have hEa : e a ∈ G.hodgeClasses 2 := by
      change e.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] a) ∈ G.piece 2 2 at ha
      rw [LinearMap.baseChange_tmul] at ha
      exact ha
    exact hLift ⟨e a,hEa,DFunLike.congr_fun he a⟩

/-- The individual types of the interior realization are independent of
the smooth projective compactification. -/
theorem cubicInteriorHodgeRealization_piece_eq (localization : ProjectiveBoundaryLocalizationDegreeFive)
    {W V : Variety} (hW : W.complexDimension = 4) (hV : V.complexDimension = 4)
    (u : U q hJ ⟶ W.toOver) (v : U q hJ ⟶ V.toOver)
    [IsIntegral (U q hJ).left] [Nonempty (U q hJ).left]
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    {G₁ G₂ : Pure (cubicFamilyIntersectionCohomology q 4) 4}
    (h₁ : CubicInteriorHodgeRealization q hJ W u G₁)
    (h₂ : CubicInteriorHodgeRealization q hJ V v G₂) (i : ℕ × ℕ) :
    G₁.piece i.1 i.2 = G₂.piece i.1 i.2 := by
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hi : Function.Injective ((J q hJ).baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (cubicIH4ToAlgebraicRegularBetti_injective q hJ)
  apply Submodule.map_injective_of_injective hi
  rw [h₁ i, h₂ i, compactWeightFourPiece_eq_of_commonSmoothOpen localization u v inferInstance
    (movingCubicRegularOver_smooth q hJ) hW hV i]

#print axioms cubicIH4ToAlgebraicRegularBetti_range_eq_compactInterior
#print axioms exists_cubicCompactInteriorPure
#print axioms cubicInteriorHodgeRealization_piece_eq

end
end MumfordUpstream.CubicAmbientTopology

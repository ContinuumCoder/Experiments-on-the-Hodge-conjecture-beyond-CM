import MumfordUpstream.CubicCompactInteriorPure
import MumfordUpstream.HodgeFiltrationVariation
import MumfordUpstream.PureHodgeStableSubquotient
import MumfordUpstream.ProjectiveBoundaryLocalizationProof

/-! The native interior Hodge filtration is carried by the ordinary
filtered cohomology of the projective model. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (fourfold_openRestriction_stableHodgeKernel projectiveBoundaryLocalizationDegreeFive_proved)
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open MumfordUpstream.CompactWeightFourQuotient MumfordUpstream.HodgeFiltrationVariation
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))
  (W : Variety) (hW : W.complexDimension = 4) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
  [IsOpenImmersion u.left] [Nonempty (movingCubicRegularOver q hJ).left]

include hW in
/-- A pure realization with the prescribed intersection pieces is
obtained from the ordinary projectors and the proven boundary localization. -/
theorem exists_cubicCompactPureOfProjectors :
    ∃ G : Pure (cubicFamilyIntersectionCohomology q 4) 4, CubicInteriorHodgeRealization q hJ W u G := by
  let H := projectiveBettiPure W 4 (by decide)
  let r : W.rationalCohomology 4 →ₗ[ℚ] schemeBetti Q (movingCubicRegularOver q hJ) 4 := (schemeBettiMap Q 4 u).hom
  let E := openInteriorSubspace W u
  let I := E.map r
  let loc := projectiveBoundaryLocalizationDegreeFive_proved
  have hR (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] W.rationalCohomology 4) (hx : r.baseChange ℂ x = 0) :
      r.baseChange ℂ (pureProjector H i x) = 0 :=
    fourfold_openRestriction_stableHodgeKernel loc W hW u i x hx
  have hE (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] W.rationalCohomology 4)
      (hx : x ∈ (E.subtype.baseChange ℂ).range) : pureProjector H i x ∈ (E.subtype.baseChange ℂ).range :=
    projectiveOpenInterior_hodgeStable loc W hW u i x hx
  obtain ⟨G,hG⟩ := exists_pureImage_of_stableSubmodule H E r hR hE
  let e := cubicCompactInteriorEquiv q hJ W u
  let eC := complexifyEquiv e
  let J := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
  have he : I.subtype.comp e.toLinearMap = J := rfl
  have heC : (I.subtype.baseChange ℂ).comp eC.toLinearMap = J.baseChange ℂ := by
    change (I.subtype.baseChange ℂ).comp (e.toLinearMap.baseChange ℂ) = _
    rw [← LinearMap.baseChange_comp,he]
  have hRange : (I.subtype.baseChange ℂ).range = (J.baseChange ℂ).range := by
    rw [← heC,LinearMap.range_comp,LinearMap.range_eq_top.mpr eC.surjective,Submodule.map_top]
  refine ⟨pullbackPure e G,?_⟩
  intro i
  change ((G.piece i.1 i.2).comap eC.toLinearMap).map (J.baseChange ℂ) =
    (H.piece i.1 i.2).map (r.baseChange ℂ) ⊓ (J.baseChange ℂ).range
  rw [← heC,Submodule.map_comp,Submodule.map_comap_eq_of_surjective eC.surjective,hG i,heC,hRange]

omit [IsOpenImmersion u.left] [Nonempty (movingCubicRegularOver q hJ).left] in
/-- The indicated filtered lift uses the same restriction map as the
realization, in all degrees of the Hodge filtration. -/
theorem cubicInteriorFiltration_le_projectiveRestriction
    {G : Pure (cubicFamilyIntersectionCohomology q 4) 4} (hG : CubicInteriorHodgeRealization q hJ W u G)
    (k : ℤ) :
    (pureFiltration G k).map ((cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ) ≤
      (pureFiltration (projectiveBettiPure W 4 (by decide)) k).map ((schemeBettiMap Q 4 u).hom.baseChange ℂ) := by
  unfold pureFiltration
  simp only [Submodule.map_iSup]
  refine iSup_le (fun p => iSup_le (fun s => iSup_le (fun hs => ?_)))
  refine le_iSup_of_le p (le_iSup_of_le s (le_iSup_of_le hs ?_))
  exact (hG (p,s)).le.trans inf_le_left

#print axioms exists_cubicCompactPureOfProjectors
#print axioms cubicInteriorFiltration_le_projectiveRestriction

end
end MumfordUpstream.CubicAmbientTopology

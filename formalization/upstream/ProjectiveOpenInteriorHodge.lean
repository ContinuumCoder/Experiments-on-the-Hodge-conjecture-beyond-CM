import MumfordUpstream.ProjectiveOpenInteriorPairing
import MumfordUpstream.ProjectiveMiddleHodgeOrthogonality
import MumfordUpstream.FourfoldBoundaryHodgeKernel
import MumfordUpstream.InteriorAnnihilatorComplexification
import MumfordUpstream.PureHodgeInteriorImage

/-! The compact-support image on a smooth projective fourfold is stable under its Hodge projectors. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford.Coniveau
open MumfordUpstream
open MumfordUpstream.InteriorAnnihilatorComplexification
open MumfordUpstream.ProjectiveBettiPure MumfordUpstream.PureHodgeTransport
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private theorem complex_range_of_orthogonal_complement {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (B : LinearMap.BilinForm ℚ V) (hSym : B.IsSymm) (hND : B.Nondegenerate)
    (E : Submodule ℚ V) (r : V →ₗ[ℚ] W)
    (h : ∀ x, r x = 0 ↔ ∀ y ∈ E, B x y = 0) (z : ℂ ⊗[ℚ] V) :
    z ∈ (E.subtype.baseChange ℂ).range ↔
      ∀ y, r.baseChange ℂ y = 0 → B.baseChange ℂ z y = 0 := by
  have hK : r.ker = B.orthogonal E := by
    ext x
    rw [LinearMap.mem_ker, h x]
    change _ ↔ ∀ y ∈ E, B y x = 0
    simp only [hSym.eq]
  have hE : E = B.orthogonal r.ker := by
    rw [hK, LinearMap.BilinForm.orthogonal_orthogonal hND hSym.isRefl]
  have hDual (x : V) : E.mkQ x = 0 ↔ ∀ y ∈ r.ker, B x y = 0 := by
    change Submodule.Quotient.mk (p := E) x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, hE]
    change (∀ y ∈ r.ker, B y x = 0) ↔ _
    simp only [hSym.eq]
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  have hFlatE : (E.mkQ.baseChange ℂ).ker = (E.subtype.baseChange ℂ).range := by
    change (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ E.mkQ).ker =
      (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ E.subtype).range
    rw [Module.Flat.ker_lTensor_eq ℂ ℂ E.mkQ, Submodule.ker_mkQ]
  have hFlatR : (r.baseChange ℂ).ker = (r.ker.subtype.baseChange ℂ).range :=
    Module.Flat.ker_lTensor_eq ℂ ℂ r
  rw [← hFlatE, LinearMap.mem_ker, baseChange_restrict_eq_zero_iff_annihilator B r.ker E.mkQ hDual z,
    ← hFlatR]
  simp only [LinearMap.mem_ker]

abbrev openInteriorSubspace (W : Variety)
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : U ⟶ W.toOver) [IsOpenImmersion u.left] :=
  (projectiveOpenInteriorExtension W u 4).hom.range

theorem projectiveOpenInterior_hodgeStable (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (W : Variety) (hW : W.complexDimension = 4)
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : U ⟶ W.toOver) [Nonempty U.left] [IsOpenImmersion u.left]
    (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] W.rationalCohomology 4)
    (hx : x ∈ ((openInteriorSubspace W u).subtype.baseChange ℂ).range) :
    pureProjector (projectiveBettiPure W 4 (by decide)) i x ∈
      ((openInteriorSubspace W u).subtype.baseChange ℂ).range := by
  let : FiniteDimensional ℚ (W.rationalCohomology 4) := integralProjective_cohomology_finite W 4
  let r := (schemeBettiMap (ModuleCat.of ℚ ℚ) 4 u).hom
  let B := pairingLinear W 4 4 (by rw [hW])
  obtain ⟨hSym,hND⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  have hDual := complex_range_of_orthogonal_complement B hSym hND (openInteriorSubspace W u) r
    (projectiveOpenInteriorExtension_orthogonal W u hW)
  apply (hDual _).mpr
  intro y hy
  rw [projectiveMiddlePairing_projector_adjoint W hW i x y]
  exact (hDual x).mp hx _ (fourfold_openRestriction_stableHodgeKernel localization W hW u i.swap y hy)

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The middle compact-support restriction image of a projective open has
the induced pure pieces and rational diagonal lifts on the compact model. -/
theorem exists_projectiveOpenInteriorPure (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (W : Variety) (hW : W.complexDimension = 4)
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (u : U ⟶ W.toOver) [Nonempty U.left] [IsOpenImmersion u.left]
    (P : PurePolarization (projectiveBettiPure W 4 (by decide))) :
    let r := (schemeBettiMap Q 4 u).hom
    let H := projectiveBettiPure W 4 (by decide)
    let I := (openInteriorSubspace W u).map r
    ∃ G : Pure I 4,
      (∀ i : ℕ × ℕ, (G.piece i.1 i.2).map (I.subtype.baseChange ℂ) =
        (H.piece i.1 i.2).map (r.baseChange ℂ) ⊓ (I.subtype.baseChange ℂ).range) ∧
      (G.hodgeClasses 2).map I.subtype ≤ (H.hodgeClasses 2).map r := by
  let r : W.rationalCohomology 4 →ₗ[ℚ] schemeBetti Q U 4 := (schemeBettiMap Q 4 u).hom
  let H : Pure (W.rationalCohomology 4) 4 := projectiveBettiPure W 4 (by decide)
  let E : Submodule ℚ (W.rationalCohomology 4) := openInteriorSubspace W u
  let : FiniteDimensional ℚ (W.rationalCohomology 4) := integralProjective_cohomology_finite W 4
  have hR (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] W.rationalCohomology 4) (hx : r.baseChange ℂ x = 0) :
      r.baseChange ℂ (pureProjector H i x) = 0 :=
    fourfold_openRestriction_stableHodgeKernel localization W hW u i x hx
  have hE (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] W.rationalCohomology 4)
      (hx : x ∈ (E.subtype.baseChange ℂ).range) :
      pureProjector H i x ∈ (E.subtype.baseChange ℂ).range :=
    projectiveOpenInterior_hodgeStable localization W hW u i x hx
  exact exists_pureInteriorImage (p := 2) H P r E hR hE

#print axioms projectiveOpenInterior_hodgeStable
#print axioms exists_projectiveOpenInteriorPure

end
end Mumford.Betti

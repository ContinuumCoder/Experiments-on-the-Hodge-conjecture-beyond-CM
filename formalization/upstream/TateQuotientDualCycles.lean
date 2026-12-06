import MumfordUpstream.SurfaceSupportQuotientDetection
import MumfordUpstream.ProjectiveBettiPure
import MumfordUpstream.SurfaceCorrespondenceHodge
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! The Poincaré-dual tests for a Tate quotient of the middle cohomology
of a projective fourfold are themselves Hodge classes. -/

namespace Mumford.Betti

open CategoryTheory
open MumfordUpstream.PureHodgeTransport MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Pairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev H (W : Variety) := projectiveBettiPure W 4 (by decide)
private abbrev D (W : Variety) := W.rationalCohomology 4
private abbrev E (W : Variety) := bettiComplexificationEquiv W 4

variable (W : Variety) {L : Type} [AddCommGroup L] [Module ℚ L] (q : D W →ₗ[ℚ] L)

private theorem middlePiece_generates_complexQuotient
    (hQ : (W.rationalHodgeClasses 2).map q = ⊤) :
    ((H W).piece 2 2).map (q.baseChange ℂ) = ⊤ := by
  apply top_unique
  have hAll (z : ℂ ⊗[ℚ] L) : z ∈ ((H W).piece 2 2).map (q.baseChange ℂ) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul c y =>
      obtain ⟨x,hx,rfl⟩ := (show y ∈ (W.rationalHodgeClasses 2).map q from hQ.symm ▸ Submodule.mem_top)
      have h : (1 : ℂ) ⊗ₜ[ℚ] x ∈ (H W).piece 2 2 := by
        change x ∈ (H W).hodgeClasses 2
        rwa [projectiveBettiPure_hodgeClasses_two]
      refine ⟨c • ((1 : ℂ) ⊗ₜ[ℚ] x),Submodule.smul_mem _ c h,?_⟩
      rw [map_smul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact fun z _ => hAll z

/-- A Hodge-stable kernel and rational diagonal generators force every
off-diagonal Hodge component to vanish in the complexified quotient. -/
theorem complexification_kills_offDiagonal_of_TateQuotient
    (hQ : (W.rationalHodgeClasses 2).map q = ⊤)
    (hK : ∀ i x, q.baseChange ℂ x = 0 → q.baseChange ℂ (pureProjector (H W) i x) = 0) :
    ∀ v ∈ offDiagonalBettiSubspace W 2, q.baseChange ℂ ((E W).symm v) = 0 := by
  let F := q.baseChange ℂ
  let P := F.comp (E W).symm.toLinearMap
  apply linearMap_eq_zero_on_offDiagonal W 2 P
  intro i hi v hv
  let x := (E W).symm v
  have hType : x ∈ (H W).piece i.val.1 i.val.2 := by
    apply (projectiveBettiPure_piece (by decide) i.property x).mpr
    change E W ((E W).symm v) ∈
      OAI.Analysis.HodgeTheory.Decomposition.Definitions.hodgePiece W.presentation 4 i
    simpa only [LinearEquiv.apply_symm_apply] using hv
  have hi' : (2,2) ≠ i.val := by
    intro h
    exact hi (Subtype.ext h.symm)
  have hTop := middlePiece_generates_complexQuotient W q hQ
  obtain ⟨y,hy,hyEq⟩ := (show F x ∈ ((H W).piece 2 2).map F from hTop.symm ▸ Submodule.mem_top)
  have hz : F (x - y) = 0 := by rw [map_sub,hyEq,sub_self]
  have hp := hK i.val (x-y) hz
  rw [map_sub, pureProjector_apply_of_mem _ _ hType, pureProjector_apply_of_mem_ne _ hy hi', sub_zero] at hp
  exact hp

private theorem rationalAnnihilator_isHodge (hW : W.complexDimension = 4)
    (hQ : (W.rationalHodgeClasses 2).map q = ⊤)
    (hK : ∀ i x, q.baseChange ℂ x = 0 → q.baseChange ℂ (pureProjector (H W) i x) = 0)
    (a : D W) (ha : ∀ x, q x = 0 → pairing W 4 4 (by omega) a x = 0) :
    a ∈ W.rationalHodgeClasses 2 := by
  let h : 4 + 4 = 2 * W.complexDimension := by omega
  let decom := OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration
  change (W.rationalCohomologyInclusion 4 a) ∈ W.pureBettiSubspace 2 2
  apply mem_diagonal_of_annihilates_offDiagonal (projectiveComplexPairing W 4 4 h)
    (W.pureBettiSubspace 2 2) (offDiagonalBettiSubspace W 2)
    (W.pureBettiSubspace 2 2) (offDiagonalBettiSubspace W 2)
    (diagonal_sup_offDiagonal decom W 2) (diagonal_sup_offDiagonal decom W 2)
    (projectiveComplexPairing_left_nondegenerate W 4 4 h)
    (projectivePairing_diagonal_offDiagonal W 2 2 h)
    (projectivePairing_offDiagonal_diagonal W 2 2 h)
  intro v hv
  let F := q.baseChange ℂ
  let t := (E W).symm v
  let _ : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let _ : Module.Flat ℚ ℂ := Module.Flat.of_free
  have ht : t ∈ F.ker := complexification_kills_offDiagonal_of_TateQuotient W q hQ hK v hv
  have hRange : F.ker = (q.ker.subtype.baseChange ℂ).range := Module.Flat.ker_lTensor_eq ℂ ℂ q
  obtain ⟨z,hz⟩ := (show t ∈ (q.ker.subtype.baseChange ℂ).range from hRange ▸ ht)
  have hV : v = E W (q.ker.subtype.baseChange ℂ z) := by rw [hz]; exact ((E W).apply_symm_apply v).symm
  rw [hV, projectiveComplexPairing_rational_cap]
  clear hV hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | tmul c x =>
    change evaluateComplexOnRationalHomology (TopCat.of W.analyticSpace) 4
      (singularCohomologyComplexification _ 4 (q.ker.subtype.baseChange ℂ (c ⊗ₜ[ℚ] x)))
      ((W.poincareDuality 4 4 h).hom a) = 0
    rw [LinearMap.baseChange_tmul, singularCohomologyComplexification_tmul,
      evaluateComplexOnRationalHomology_smul_rational]
    change (pairing W 4 4 h a x.val) • c = 0
    rw [ha x.val (LinearMap.mem_ker.mp x.property), zero_smul]

/-- Algebraicity in degree four supplies finite algebraic surface
tests for any Hodge-stable Tate quotient of that degree. -/
theorem exists_surfaceSupports_detecting_Tate_middleQuotient (hW : W.complexDimension = 4)
    [FiniteDimensional ℚ L] (hQ : (W.rationalHodgeClasses 2).map q = ⊤)
    (hK : ∀ i x, q.baseChange ℂ x = 0 → q.baseChange ℂ (pureProjector (H W) i x) = 0)
    (hAlg : W.rationalHodgeClasses 2 ≤ W.rationalAlgebraicClasses 2) :
    ∃ (n : ℕ) (T : Fin n → DimensionCycleSupport W 2),
      ∀ x : D W, (∀ i, pairing W 4 4 (by omega) (T i).rationalCycleClass x = 0) → q x = 0 :=
  exists_surfaceSupports_detecting_middleQuotient W hW q
    (fun a ha => hAlg (rationalAnnihilator_isHodge W q hW hQ hK a ha))

#print axioms complexification_kills_offDiagonal_of_TateQuotient
#print axioms exists_surfaceSupports_detecting_Tate_middleQuotient

end

end Mumford.Betti


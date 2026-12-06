import MumfordUpstream.BranchUnionSupport
import MumfordUpstream.CurveOmittedFiberPairing
import MumfordUpstream.SupportedPushforward

/-! # Boundary fibres in the graph transfer -/

namespace Mumford.Betti

open CategoryTheory Set TopologicalSpace
open Mumford.Coniveau
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- If the entire graph fibre projects into the marked boundary of the
product, the transpose of the graph action on any ordered five-factor cup
vanishes on the inverse image of a neighborhood of that parameter. -/
theorem graphTranspose_zero_near_branch_parameter
    {X R W P : Variety} {B : TopCat.{0}} [T2Space B]
    (φ : TopCat.of X.analyticSpace ⟶ B)
    (π : X.toOver ⟶ W.toOver) (q : R.toOver ⟶ W.toOver) (p : R.toOver ⟶ P.toOver)
    (b : B)
    (C : Fin 5 → Variety) (pr : ∀ i, P.toOver ⟶ (C i).toOver)
    (F : ∀ i, Set (C i).analyticSpace) (hF : ∀ i, (F i).Finite)
    (hBranch : ∀ (x : X.analyticSpace) (r : R.analyticSpace), pointsMap π x = pointsMap q r → φ x = b →
      pointsMap p r ∈ ⋃ i, (pointsMap (pr i)) ⁻¹' F i)
    (hR : 5 + 5 = 2 * R.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
    (β : P.rationalCohomology 5) (hβ : β ∈ Submodule.span ℚ (range (fiveFactorCup C pr))) :
    ∃ U : Opens B, b ∈ U ∧
      Functor.singularCohomologyPullback Q ((Opens.map φ).obj U).inclusion' 5
        (pullback π 5 (pushforward q 5 5 5 hR hW (pullback p 5 β))) = 0 := by
  obtain ⟨O, hO, hzero⟩ := span_fiveFactorCup_zero_near_branch_union C pr F hF
  let SP := (O : Set P.analyticSpace)ᶜ
  let SR := (pointsMap p) ⁻¹' SP
  let SW := (pointsMap q) '' SR
  let SX := (pointsMap π) ⁻¹' SW
  let SB := φ '' SX
  have hP : β ∈ supportedCohomology P SP 5 := by
    rw [supportedCohomology_eq_ker]
    change β ∈ (subspaceCohomologyRestriction Q (TopCat.of P.analyticSpace)
      ((O : Set P.analyticSpace)ᶜᶜ) 5).hom.ker
    rw [compl_compl, LinearMap.mem_ker]
    exact hzero β hβ
  have hClosedR : IsClosed SR := O.isOpen.isClosed_compl.preimage (pointsMap p).hom.continuous
  have hCompactW : IsCompact SW := hClosedR.isCompact.image (pointsMap q).hom.continuous
  have hClosedX : IsClosed SX := hCompactW.isClosed.preimage (pointsMap π).hom.continuous
  have hClosedB : IsClosed SB := (hClosedX.isCompact.image φ.hom.continuous).isClosed
  let U : Opens B := ⟨SBᶜ, hClosedB.isOpen_compl⟩
  have hU : b ∈ U := by
    change b ∉ SB
    rintro ⟨x, ⟨r, hr, hxr⟩, he⟩
    exact hr (hO (hBranch x r hxr.symm he))
  have hSupportR := pullback_mem_supportedCohomology p (Subset.rfl : SR ⊆ SR) 5 hP
  have hSupportW := pushforward_transports_supportedCohomology q 5 hR hW hClosedR hCompactW.isClosed
    (fun r hr => ⟨r, hr, rfl⟩) hSupportR
  have hPre : (pointsMap π) ⁻¹' SW ⊆
      (((Opens.map φ).obj U : Opens X.analyticSpace) : Set X.analyticSpace)ᶜ := by
    intro x hx
    change φ x ∈ SBᶜᶜ
    rw [compl_compl]
    exact ⟨x, hx, rfl⟩
  have hSupportX := pullback_mem_supportedCohomology π hPre 5 hSupportW
  rw [supportedCohomology_eq_ker, compl_compl, LinearMap.mem_ker] at hSupportX
  exact ⟨U, hU, hSupportX⟩

/-- Compact residuals supported over finitely many parameters with marked
graph fibres vanish under the projected graph transfer. -/
theorem projectedGraphTransfer_zero_on_omittedBranchFibres
    {X R W P : Variety} {B : TopCat.{0}} [T2Space B]
    (φ : TopCat.of X.analyticSpace ⟶ B)
    (π : X.toOver ⟶ W.toOver) (q : R.toOver ⟶ W.toOver) (p : R.toOver ⟶ P.toOver)
    (D : Finset B)
    (C : Fin 5 → Variety) (pr : ∀ i, P.toOver ⟶ (C i).toOver)
    (F : ∀ i, Set (C i).analyticSpace) (hF : ∀ i, (F i).Finite)
    (hBranch : ∀ (x : X.analyticSpace) (r : R.analyticSpace), pointsMap π x = pointsMap q r → φ x ∈ D →
      pointsMap p r ∈ ⋃ i, (pointsMap (pr i)) ⁻¹' F i)
    (hX : 5 + 5 = 2 * X.complexDimension) (hR : 5 + 5 = 2 * R.complexDimension)
    (hW : 5 + 5 = 2 * W.complexDimension) (hP : 5 + 5 = 2 * P.complexDimension)
    (e e' : Module.End ℚ (P.rationalCohomology 5))
    (hAdj : ∀ x y, pairing P 5 5 hP (e x) y = pairing P 5 5 hP x (e' y))
    (hImage : ∀ y, e' y ∈ Submodule.span ℚ (range (fiveFactorCup C pr)))
    (a : X.rationalCohomology 5)
    (ha : subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (φ ⁻¹' (D : Set B)ᶜ) 5 a = 0) :
    e (pushforward p 5 5 5 hR hP (pullback q 5 (pushforward π 5 5 5 hX hW a))) = 0 :=
  projectedGraphTransfer_zero_on_omittedFibres_of_localZero φ D π q p hX hR hW hP e e' hAdj
    (fun y b hb => graphTranspose_zero_near_branch_parameter φ π q p b C pr F hF
      (fun x r hxr hx => hBranch x r hxr (hx ▸ hb)) hR hW (e' y) (hImage y)) a ha

#print axioms graphTranspose_zero_near_branch_parameter
#print axioms projectedGraphTransfer_zero_on_omittedBranchFibres

end

end Mumford.Betti

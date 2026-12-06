import MumfordUpstream.CubicFamilyIntrinsicIH
import MumfordUpstream.CubicFamilyOrdinarySupportKernel
import MumfordUpstream.CubicBranchParameterFibres

/-! The intrinsic rational intersection group of the moving cubic and
the joint ordinary relative Betti germ kernel have the same oriented
lower supported model. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set MvPolynomial
open Mumford.Cubic
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.AmbientBettiComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Intrinsic intersection cohomology in degree four identifies with the
joint ordinary relative Betti kernel at the two actual projective sections. -/
def cubicFamilyIH4OrdinaryPointKernelEquiv (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2)) :
    cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ] cubicFamilyOrdinaryPointKernel q :=
  (rationalIsoOfAdditiveIso ((cubicFamilyAdditiveLowerSupportIH4Iso q hJ).symm ≪≫
    cubicFamilyLowerSupportOrdinaryKernelIso q (le_of_eq hJ))).toLinearEquiv

/-- A nonempty principal open of the ordered branch configurations
gives the intrinsic ordinary point-kernel comparison for each power
reparametrization away from a finite set of fixed parameters. -/
theorem exists_branchOpen_cofinite_ordinaryPointKernel :
    ∃ g : MvPolynomial IncidenceIndex ℂ, g ≠ 0 ∧ ∀ p : IncidenceIndex → ℂ, eval p g ≠ 0 →
    ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
      let t : CubicBranchParameter := Sum.elim p (fun _ => c ^ m)
      c ≠ 0 ∧ Function.Injective p ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        Nonempty (cubicFamilyIntersectionCohomology t.toPlaneParameter 4 ≃ₗ[ℚ]
          cubicFamilyOrdinaryPointKernel t.toPlaneParameter) := by
  obtain ⟨g,hg,h⟩ := exists_branchOpen_cofinite_fixedCubic
  refine ⟨g,hg,fun p hp m hm => ?_⟩
  obtain ⟨bad,hfin,hgood⟩ := h p hp m hm
  refine ⟨bad,hfin,fun c hc => ?_⟩
  obtain ⟨h₁,h₂,h₃,hJ⟩ := hgood c hc
  exact ⟨h₁,h₂,h₃,⟨cubicFamilyIH4OrdinaryPointKernelEquiv _ hJ⟩⟩

#print axioms cubicFamilyIH4OrdinaryPointKernelEquiv
#print axioms exists_branchOpen_cofinite_ordinaryPointKernel

end

end MumfordUpstream.CubicAmbientTopology

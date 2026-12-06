import MumfordUpstream.AffineClosedAnalyticResidue
import MumfordUpstream.CartierResidueSheafSequence

/-! The global Cartier residue, evaluated on a crossing chart, agrees
with the native analytic residue under the normal-coordinate
normalization. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] sectionAlgebra Smooth.SymbolPointwise.tangentNormedGroup
  Smooth.SymbolPointwise.tangentNormedSpace
  CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData} (U : CartierCrossingSectionChart Y i E)

private abbrev InvertibleIdeal {Z : Scheme.{0}} (I : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev A := Γ(Y.left,U.U.1)
private abbrev B := Γ((Over.mk (i ≫ Y.hom)).left,i ⁻¹ᵁ U.U.1)
private abbrev eqv := closedCartierSectionEquiv Y i U.U U.c.g U.g_conormal
private abbrev r := closedSectionAlgebraMap Y i U.U.1

variable {VE VF M N : Type} [NormedAddCommGroup VE] [NormedSpace ℝ VE]
  [NormedAddCommGroup VF] [NormedSpace ℝ VF]
  [TopologicalSpace M] [ChartedSpace VE M] [IsManifold 𝓘(ℝ,VE) ∞ M]
  [TopologicalSpace N] [ChartedSpace VF N] [IsManifold 𝓘(ℝ,VF) ∞ N]

/-- The actual section of the global algebraic residue sheaf, in its
strict numerator chart, gives the normal contraction of the ambient
numerator divided by the remaining boundary equation. -/
theorem cartierResidueSheafMap_analyticNormalizedChart
    (hT : InvertibleIdeal (i.ker*E)) (hD : InvertibleIdeal (E.comap i)) (q : ℕ)
    (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
    (φ : A U →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : A U, ContMDiff 𝓘(ℝ,VE) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B U →ₐ[ℂ] C(N,ℂ)) (hψ : ∀ b : B U, ContMDiff 𝓘(ℝ,VF) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (j : N → M) (hj : ContMDiff 𝓘(ℝ,VF) 𝓘(ℝ,VE) ∞ j)
    (heval : ∀ a y, ψ (r U a) y = φ a (j y))
    (x : N) (v : Fin q → TangentSpace 𝓘(ℝ,VF) x)
    (n : TangentSpace 𝓘(ℝ,VE) (j x))
    (hn : Smooth.SymbolPointwise.functionCovector φ hφ U.c.g (j x) (fun _ => n) = 1)
    (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) :
    let S := (cartierResidueSheafMap hT hD q hBasis).val.app (op U.U.1)
      (U.additional.total.sections hT (q+1) w)
    let a := (U.strictChart.sections hD q).symm S
    (ψ (eqv U U.c.tStrict) x)⁻¹ * smoothExteriorAt ψ hψ q x v a.val =
      (φ U.c.t (j x))⁻¹ *
        smoothExteriorAt φ hφ (q+1) (j x)
          (Fin.cons n (fun k => mfderiv 𝓘(ℝ,VF) 𝓘(ℝ,VE) j x (v k))) w.val := by
  dsimp only
  rw [show (cartierResidueSheafMap hT hD q hBasis).val.app (op U.U.1)
      (U.additional.total.sections hT (q+1) w) =
      U.residue hT hD q (U.additional.total.sections hT (q+1) w) from
    cartierResidueSheafMap_app hT hD q hBasis (Sum.inl U)
      (U.additional.total.sections hT (q+1) w),
    U.residue_apply hT hD q w]
  have hEq : affineClosedResidueSection Y i U.U U.c U.g_conormal E U.t_principal hD q w =
      U.strictChart.sections hD q (affineClosedResidueNumerator Y i U.U U.c U.g_conormal q w) := rfl
  rw [hEq,LinearEquiv.symm_apply_apply]
  exact affineClosedResidue_normalizedChart Y i U.U U.c U.g_conormal φ hφ ψ hψ j hj heval q x v n hn w

#print axioms cartierResidueSheafMap_analyticNormalizedChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

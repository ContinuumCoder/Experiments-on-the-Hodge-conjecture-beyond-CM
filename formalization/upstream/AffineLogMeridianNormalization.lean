import MumfordUpstream.AlgebraicAffineLogComplementRealization
import MumfordUpstream.LogarithmicAlgebraicRealization
import Mumford.CubicNativePrincipalResidue

/-! On a principal smooth divisor, the native logarithmic numerator
for the defining equation has residue one and the normalized Betti
image of the actual normal meridian. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory Set TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A : Type} [CommRing A] [Algebra ℂ A]

private def exteriorZeroUnit : ⋀[A]^0 Ω[A⁄ℂ] :=
  exteriorPower.ιMulti A 0 (fun i => Fin.elim0 i)

/-- The genuine numerator for the algebraic form (dt/t). -/
def nativeLogMeridian (t : A) : logNumeratorLattice (K := ℂ) 1 t := by
  refine ⟨logNumeratorMap 0 t exteriorZeroUnit,?_⟩
  refine ⟨0,?_⟩
  change t • (0 : ⋀[A]^2 Ω[A⁄ℂ]) = logNumeratorMap 1 t (logNumeratorMap 0 t exteriorZeroUnit)
  rw [smul_zero,logNumeratorMap_squared]

theorem nativeLogMeridian_val (t : A) :
    (nativeLogMeridian t).val = exteriorPower.ιMulti A 1 (fun _ => D ℂ A t) := by
  change logNumeratorMap 0 t (exteriorPower.ιMulti A 0 _) = _
  rw [logNumeratorMap_ιMulti]
  congr 1
  funext i
  fin_cases i
  rfl

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem nativeLogMeridian_closed (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t) :
    nativeLogDifferential b 1 t ht (nativeLogMeridian t) = 0 := by
  have hQ : logNumeratorQuotient b 1 t ht (nativeLogMeridian t) = 0 := by
    apply exterior_smul_injective b 2 ht
    change t • logNumeratorQuotient b 1 t ht (nativeLogMeridian t) = t • 0
    rw [logNumeratorQuotient_spec,smul_zero]
    change logNumeratorMap 1 t (logNumeratorMap 0 t exteriorZeroUnit) = 0
    exact logNumeratorMap_squared 0 t _
  apply Subtype.ext
  change nativeExteriorDerivative A 1 (nativeLogMeridian t).val -
      logNumeratorQuotient b 1 t ht (nativeLogMeridian t) = 0
  rw [hQ,sub_zero,nativeLogMeridian_val]
  apply Subtype.ext
  have h := nativeExteriorDerivative_symbol_val A 1 (1 : A) (fun _ => t)
  change (nativeExteriorDerivative A 1 (exteriorPower.ιMulti A 1 (fun _ => D ℂ A t))).val = 0
  simpa only [one_smul,Derivation.map_one_eq_zero,map_zero,zero_mul] using h

theorem nativeLogMeridian_residue (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (t : A) (h : D ℂ A t = b i) :
    hypersurfaceResidue b i 0 t (nativeLogMeridian t).val =
      exteriorPower.ιMulti (hypersurfaceRing t) 0 (fun i => Fin.elim0 i) := by
  have hR : logResidueRepresentative (K := ℂ) 0 t (nativeLogMeridian t).val exteriorZeroUnit := by
    refine ⟨0,?_⟩
    change logNumeratorMap 0 t exteriorZeroUnit = logNumeratorMap 0 t exteriorZeroUnit + t • 0
    rw [smul_zero,add_zero]
  rw [hypersurfaceResidue_of_representative b i 0 t h _ _ hR]
  unfold exteriorZeroUnit
  rw [coefficientExteriorMap_mk]
  congr 1
  funext j
  exact Fin.elim0 j

variable {B E X : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ,E) ∞ X]

/-- The genuine numerator realizes as the algebraic unit symbol used in
the smooth integration and ordinary residue comparisons. -/
theorem nativeLogMeridian_toSmooth (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t) (φ : B →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) :
    (nativeLogToSmoothComplement b t ht u hu φ hφ).f 1 (nativeLogMeridian t) =
      Smooth.CochainMap.smoothFormMap φ hφ 1 (Algebraic.Forms.formSymbol B ![(↑u⁻¹ : B),(u : B)]) := by
  rw [nativeLogToSmoothComplement_apply]
  congr 1
  apply (Exterior.Forms.exteriorFormsEquiv B 1).injective
  rw [LinearEquiv.apply_symm_apply,Exterior.Forms.exteriorFormsEquiv_symbol,nativeLogMeridian_val,
    coefficientExteriorMap_mk]
  congr 2
  funext i
  fin_cases i
  rw [map_D,← hu]
  rfl

#print axioms nativeLogMeridian_closed
#print axioms nativeLogMeridian_residue
#print axioms nativeLogMeridian_toSmooth

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

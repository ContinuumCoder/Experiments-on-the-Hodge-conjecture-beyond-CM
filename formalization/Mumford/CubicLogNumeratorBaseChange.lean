import Mumford.CubicLogNumeratorLattice
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-! The intrinsic numerator condition is a kernel whose obstruction and
defining map are compatible with étale restriction. -/

namespace Mumford.Cubic

open KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open scoped Pointwise

noncomputable section
set_option maxHeartbeats 750000

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

def logNumeratorObstruction (q : ℕ) (t : A) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] QuotSMulTop t (⋀[A]^(q+1) Ω[A⁄K]) :=
  (Submodule.mkQ _).comp (logNumeratorMap q t)

theorem logNumeratorObstruction_ker (q : ℕ) (t : A) :
    LinearMap.ker (logNumeratorObstruction (K := K) q t) = logNumeratorLattice q t := by
  ext v
  change (Submodule.Quotient.mk (logNumeratorMap q t v) = 0) ↔
    ∃ w : ⋀[A]^(q+1) Ω[A⁄K], t • w = logNumeratorMap q t v
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem logNumeratorMap_ιMulti (q : ℕ) (t : A) (v : Fin q → Ω[A⁄K]) :
    logNumeratorMap q t (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti A (q+1) (Fin.cons (D K A t) v) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (D K A t) * ExteriorAlgebra.ιMulti A q v =
    ExteriorAlgebra.ιMulti A (q+1) (Fin.cons (D K A t) v)
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  congr 2

theorem coefficientExteriorMap_logNumeratorMap (q : ℕ) (t : A) :
    (coefficientExteriorMap K A B (q+1)).comp (logNumeratorMap q t) =
      ((logNumeratorMap (K := K) q (algebraMap A B t)).restrictScalars A).comp
        (coefficientExteriorMap K A B q) := by
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span A q Ω[A⁄K])]
  rintro ⟨_,⟨v,rfl⟩⟩
  simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    logNumeratorMap_ιMulti,coefficientExteriorMap_mk]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

section Quotient

variable {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

def quotientScalarMap (f : M →ₗ[A] N) (t : A) :
    QuotSMulTop t M →ₗ[A] QuotSMulTop (algebraMap A B t) N :=
  Submodule.liftQ _ (((Submodule.mkQ ((algebraMap A B t) • (⊤ : Submodule B N))).restrictScalars A).comp f)
    (by
      intro m hm
      obtain ⟨m',_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
      change Submodule.Quotient.mk (f (t • m')) = 0
      rw [map_smul, ← IsScalarTower.algebraMap_smul B t (f m'), Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul (f m') (algebraMap A B t) (⊤ : Submodule B N)
        Submodule.mem_top)

private theorem quotientScalarMap_mk (f : M →ₗ[A] N) (t : A) (m : M) :
    quotientScalarMap f t (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk (f m) : QuotSMulTop (algebraMap A B t) N) := rfl

theorem quotientScalarMap_isBaseChange (f : M →ₗ[A] N) (t : A)
    (hf : IsBaseChange B f) : IsBaseChange B (quotientScalarMap (B := B) f t) := by
  refine IsBaseChange.of_right_exact B f f (quotientScalarMap (B := B) f t) ?_ ?_ hf hf
    (LinearMap.exact_lsmul_mkQ_smul_top M t) (Submodule.mkQ_surjective _)
    (LinearMap.exact_lsmul_mkQ_smul_top N (algebraMap A B t)) (Submodule.mkQ_surjective _)
  · apply LinearMap.ext
    intro m
    change f (t • m) = algebraMap A B t • f m
    rw [map_smul,IsScalarTower.algebraMap_smul]
  · apply LinearMap.ext
    exact fun m => quotientScalarMap_mk (B := B) f t m

end Quotient

theorem logNumeratorObstruction_natural (q : ℕ) (t : A) :
    (quotientScalarMap (coefficientExteriorMap K A B (q+1)) t).comp (logNumeratorObstruction q t) =
      ((logNumeratorObstruction (K := K) q (algebraMap A B t)).restrictScalars A).comp
        (coefficientExteriorMap K A B q) := by
  apply LinearMap.ext
  intro v
  change quotientScalarMap (coefficientExteriorMap K A B (q+1)) t
      (Submodule.Quotient.mk (logNumeratorMap q t v)) =
    Submodule.Quotient.mk (logNumeratorMap q (algebraMap A B t) (coefficientExteriorMap K A B q v))
  rw [quotientScalarMap_mk]
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := K) (B := B) q t) v)

def logNumeratorRestriction (q : ℕ) (t : A) :
    logNumeratorLattice (K := K) q t →ₗ[A] logNumeratorLattice (K := K) q (algebraMap A B t) :=
  ((coefficientExteriorMap K A B q).comp (logNumeratorLattice q t).subtype).codRestrict
    ((logNumeratorLattice (K := K) q (algebraMap A B t)).restrictScalars A) fun v => by
      have hv : v.val ∈ LinearMap.ker (logNumeratorObstruction (K := K) q t) :=
        (logNumeratorObstruction_ker (K := K) q t).symm ▸ v.property
      change coefficientExteriorMap K A B q v.val ∈ logNumeratorLattice q (algebraMap A B t)
      rw [← logNumeratorObstruction_ker]
      change logNumeratorObstruction q (algebraMap A B t) (coefficientExteriorMap K A B q v.val) = 0
      have h := LinearMap.congr_fun (logNumeratorObstruction_natural (K := K) (B := B) q t) v.val
      change logNumeratorObstruction q t v.val = 0 at hv
      simpa [hv] using h.symm

#print axioms logNumeratorObstruction_ker
#print axioms coefficientExteriorMap_logNumeratorMap
#print axioms logNumeratorRestriction
#print axioms quotientScalarMap_isBaseChange

end
end Mumford.Cubic

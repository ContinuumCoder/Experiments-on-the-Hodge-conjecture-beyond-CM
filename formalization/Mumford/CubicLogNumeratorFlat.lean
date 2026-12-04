import Mumford.CubicLogNumeratorBaseChange

/-! The logarithmic numerator modules commute with flat étale base
change of smooth affine coordinate rings. -/

namespace Mumford.Cubic

open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem exact_submodule_baseChange {A B M N P Q : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]
    (L : Submodule A M) (L' : Submodule B N)
    (r : L →ₗ[A] L') (rM : M →ₗ[A] N) (rP : P →ₗ[A] Q)
    (s : M →ₗ[A] P) (s' : N →ₗ[B] Q)
    (a : rM.comp L.subtype = (L'.subtype.restrictScalars A).comp r)
    (b : rP.comp s = (s'.restrictScalars A).comp rM)
    (hrM : IsBaseChange B rM) (hrP : IsBaseChange B rP)
    (e : Function.Exact L.subtype s) (e' : Function.Exact L'.subtype s') : IsBaseChange B r := by
  exact IsBaseChange.of_left_exact B r rM rP a b hrM hrP
    e L.subtype_injective e' L'.subtype_injective

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

private theorem logNumeratorObstruction_exact (q : ℕ) (t : A) :
    Function.Exact (logNumeratorLattice (K := K) q t).subtype
      (logNumeratorObstruction q t) := by
  rw [← logNumeratorObstruction_ker]
  exact LinearMap.exact_subtype_ker_map _

theorem logNumeratorRestriction_isBaseChange [Algebra.FormallyEtale A B] [Module.Flat A B]
    [Module.Free A Ω[A⁄K]] (q : ℕ) (t : A) :
    IsBaseChange B (logNumeratorRestriction (K := K) (B := B) q t) := by
  let r := logNumeratorRestriction (K := K) (B := B) q t
  let rM := coefficientExteriorMap K A B q
  let rP := quotientScalarMap (B := B) (coefficientExteriorMap K A B (q+1)) t
  let L := logNumeratorLattice (K := K) q t
  let L' := logNumeratorLattice (K := K) q (algebraMap A B t)
  let s := logNumeratorObstruction (K := K) q t
  let s' := logNumeratorObstruction (K := K) q (algebraMap A B t)
  have hM : IsBaseChange B rM := coefficientExteriorMap_isBaseChange K A B q
  have hP : IsBaseChange B rP := quotientScalarMap_isBaseChange (B := B) _ _
    (coefficientExteriorMap_isBaseChange K A B (q+1))
  have h₁ : rM.comp L.subtype = (L'.subtype.restrictScalars A).comp r := rfl
  have h₂ : rP.comp s = (s'.restrictScalars A).comp rM := logNumeratorObstruction_natural q t
  exact exact_submodule_baseChange L L' r rM rP s s' h₁ h₂ hM hP
    (logNumeratorObstruction_exact q t) (logNumeratorObstruction_exact q (algebraMap A B t))

#print axioms logNumeratorRestriction_isBaseChange

end
end Mumford.Cubic

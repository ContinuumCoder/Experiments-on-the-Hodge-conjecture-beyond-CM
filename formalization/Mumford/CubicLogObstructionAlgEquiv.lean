import Mumford.CubicIdealQuotientLogWedge
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality

/-! Transport of the simple-pole obstruction under complex-algebra
maps. Algebra isomorphisms identify the logarithmic numerator modules. -/

namespace Mumford.Cubic

open CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem simplePoleDerivativeObstruction_zero_of_algHom (f : A →ₐ[ℂ] B)
    (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ])
    (h : simplePoleDerivativeObstruction q t w = 0) :
    simplePoleDerivativeObstruction q (f t) (formsMap (CommAlgCat.ofHom f) q w) = 0 := by
  let A₀ := Ideal.span ({t} : Set A)
  let B₀ := Ideal.span ({f t} : Set B)
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  have hab : A₀ ≤ B₀.comap (algebraMap A B) := by
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Ideal.subset_span (Set.mem_singleton _)
  let a := principalLogGenerator t
  let ea := Submodule.quotEquivOfEq _ _ (idealFormSubmodule_principal (K := ℂ) (q+1) t)
  let eb := Submodule.quotEquivOfEq _ _ (idealFormSubmodule_principal (K := ℂ) (q+1) (f t))
  have ha : idealQuotientLogWedge A₀ q a w = 0 := by
    apply ea.injective
    change ea (idealQuotientLogWedge A₀ q a w) = ea 0
    rw [map_zero]
    exact (idealQuotientLogWedge_principal q t w).trans h
  have hab' := idealQuotientLogWedge_restrict A₀ B₀ hab q a w
  rw [ha, map_zero] at hab'
  have hForms := LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) w
  change _ = formsMap (CommAlgCat.ofHom f) q w at hForms
  rw [← hForms]
  exact (idealQuotientLogWedge_principal q (f t) _).symm.trans
    ((congrArg eb hab'.symm).trans (map_zero eb))

private def commAlgIsoOfEquiv (e : A ≃ₐ[ℂ] B) : CommAlgCat.of ℂ A ≅ CommAlgCat.of ℂ B where
  hom := CommAlgCat.ofHom e.toAlgHom
  inv := CommAlgCat.ofHom e.symm.toAlgHom
  hom_inv_id := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext e.symm_apply_apply
  inv_hom_id := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext e.apply_symm_apply

def exteriorFormsEquivOfAlgEquiv (e : A ≃ₐ[ℂ] B) (q : ℕ) :
    (⋀[A]^q Ω[A⁄ℂ]) ≃ₗ[ℂ] (⋀[B]^q Ω[B⁄ℂ]) :=
  ((formsFunctor q).mapIso (commAlgIsoOfEquiv e)).toLinearEquiv

theorem exteriorFormsEquivOfAlgEquiv_obstruction (e : A ≃ₐ[ℂ] B) (q : ℕ)
    (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    simplePoleDerivativeObstruction q (e t) (exteriorFormsEquivOfAlgEquiv e q w) = 0 ↔
      simplePoleDerivativeObstruction q t w = 0 := by
  constructor
  · intro h
    have h' := simplePoleDerivativeObstruction_zero_of_algHom e.symm.toAlgHom q (e t)
      (exteriorFormsEquivOfAlgEquiv e q w) h
    change simplePoleDerivativeObstruction q (e.symm (e t))
      ((exteriorFormsEquivOfAlgEquiv e q).symm (exteriorFormsEquivOfAlgEquiv e q w)) = 0 at h'
    rw [LinearEquiv.symm_apply_apply] at h'
    have hm : w ∈ logNumeratorLattice (K := ℂ) q (e.symm (e t)) :=
      simplePoleDerivativeObstruction_ker q (e.symm (e t)) ▸ h'
    rw [e.symm_apply_apply, ← simplePoleDerivativeObstruction_ker] at hm
    exact hm
  · exact simplePoleDerivativeObstruction_zero_of_algHom e.toAlgHom q t w

def logNumeratorEquivOfAlgEquiv (e : A ≃ₐ[ℂ] B) (q : ℕ) (t : A) :
    (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ ≃ₗ[ℂ]
      (logNumeratorLattice (K := ℂ) q (e t)).restrictScalars ℂ :=
  (exteriorFormsEquivOfAlgEquiv e q).ofSubmodules _ _ (by
    ext w
    rw [Submodule.mem_map_equiv]
    change (exteriorFormsEquivOfAlgEquiv e q).symm w ∈ logNumeratorLattice q t ↔
      w ∈ logNumeratorLattice q (e t)
    rw [← simplePoleDerivativeObstruction_ker, ← simplePoleDerivativeObstruction_ker]
    change _ = 0 ↔ _ = 0
    simpa only [LinearEquiv.apply_symm_apply] using
      (exteriorFormsEquivOfAlgEquiv_obstruction e q t ((exteriorFormsEquivOfAlgEquiv e q).symm w)).symm)

#print axioms simplePoleDerivativeObstruction_zero_of_algHom
#print axioms logNumeratorEquivOfAlgEquiv

end
end Mumford.Cubic

import MumfordUpstream.CubicNewtonDoublePoleAffineIdeal
import Mumford.CubicEtalePrincipalQuotient
import Mumford.RegularPrincipalIdealDescent
import Mathlib.Algebra.MvPolynomial.Division

/-! The extended Newton centre ideal contains a regular pair.
Consequently any coefficient map to the changed base vanishes
after evaluation at a point above the Newton centre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev A := NewtonAmbientRing
private abbrev S := ambientNewtonSpace
private abbrev R := Γ(S,⊤)
private abbrev e : R ≃+* A := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
private def θ (i : Fin 5) : R := e.symm (X i)

private theorem theta_mem (i : Fin 5) : θ i ∈ newtonCentreGlobalIdeal := by
  change constantCoeff (e (e.symm (X i))) = 0
  rw [e.apply_symm_apply,constantCoeff_X]

private theorem theta_span (i : Fin 5) :
    Ideal.span {θ i} = (Ideal.span {(X i : A)}).comap e.toRingHom := by
  ext z
  rw [Ideal.mem_span_singleton,Ideal.mem_comap,Ideal.mem_span_singleton]
  change e.symm (X i) ∣ z ↔ X i ∣ e z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨e w,by rw [map_mul,e.apply_symm_apply]⟩
  · rintro ⟨w,hw⟩
    refine ⟨e.symm w,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply,e.apply_symm_apply]
    exact hw

private theorem theta_regular (i : Fin 5) : IsRegular (θ i) := by
  constructor
  · intro a b h
    apply e.injective
    have h' := congrArg e h
    change e (θ i * a) = e (θ i * b) at h'
    rw [map_mul,map_mul,θ,e.apply_symm_apply] at h'
    exact (isRegular_iff_ne_zero.mpr (X_ne_zero i : (X i : A) ≠ 0)).left h'
  · intro a b h
    apply e.injective
    have h' := congrArg e h
    change e (a * θ i) = e (b * θ i) at h'
    rw [map_mul,map_mul,θ,e.apply_symm_apply] at h'
    exact (isRegular_iff_ne_zero.mpr (X_ne_zero i : (X i : A) ≠ 0)).right h'

private theorem theta_mod_regular : IsRegular (algebraMap R (hypersurfaceRing (θ 0)) (θ 1)) := by
  let J := Ideal.span {(X (0 : Fin 5) : A)}
  have hX : Prime (X (0 : Fin 5) : A) := by
    first | exact MvPolynomial.prime_X | exact MvPolynomial.X_prime
  let : J.IsPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr hX
  have hPrime : (J.comap e.toRingHom).IsPrime := Ideal.IsPrime.comap _
  let : (Ideal.span {θ 0}).IsPrime := theta_span 0 ▸ hPrime
  apply isRegular_iff_ne_zero.mpr
  intro h
  have hmem : θ 1 ∈ Ideal.span {θ 0} := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [theta_span,Ideal.mem_comap,Ideal.mem_span_singleton] at hmem
  change X (0 : Fin 5) ∣ e (e.symm (X (1 : Fin 5))) at hmem
  rw [e.apply_symm_apply] at hmem
  exact (show (0 : Fin 5) ≠ 1 by decide) (X_dvd_X.mp hmem)

/-- An étale coefficient change preserves the condition that every
linear readout of the top coefficient lies in the centre ideal. -/
theorem newtonCentreIdeal_linearMap_mem_afterEtale {B : Type} [CommRing B] [Algebra R B]
    [Algebra.Etale R B] (f : newtonCentreGlobalIdeal.map (algebraMap R B) →ₗ[B] B)
    (z : newtonCentreGlobalIdeal.map (algebraMap R B)) :
    f z ∈ newtonCentreGlobalIdeal.map (algebraMap R B) := by
  let I := newtonCentreGlobalIdeal.map (algebraMap R B)
  let x : I := ⟨algebraMap R B (θ 0),Ideal.mem_map_of_mem _ (theta_mem 0)⟩
  let y : I := ⟨algebraMap R B (θ 1),Ideal.mem_map_of_mem _ (theta_mem 1)⟩
  have hx : IsRegular x.val := Mumford.isRegular_algebraMap_of_flat (theta_regular 0)
  have hy : IsRegular (Ideal.Quotient.mk (Ideal.span {x.val}) y.val) := by
    let C := hypersurfaceRing (θ 0)
    let T := hypersurfaceRing (algebraMap R B (θ 0))
    let : Algebra C T := hypersurfaceQuotientAlgebra (A := B) (θ 0)
    let : Algebra.Etale C T := hypersurfaceQuotient_etale (A := B) (θ 0)
    exact Mumford.isRegular_algebraMap_of_flat (A := C) (B := T) theta_mod_regular
  exact idealLinearMap_mem_of_regular_pair I x y hx hy f z

open scoped TensorProduct in
/-- Any linear readout on the original affine base vanishes at a
point where the common étale change sees an extended centre ideal. -/
theorem readout_zero_of_newtonCentreIdeal
    {A₀ B K M : Type} [CommRing A₀] [CommRing B] [CommRing K]
    [AddCommGroup M] [Module A₀ M] [Algebra A₀ B] [Algebra R B] [Algebra.Etale R B]
    (eM : B ⊗[A₀] M ≃ₗ[B] newtonCentreGlobalIdeal.map (algebraMap R B))
    (η : B →+* K) (hη : newtonCentreGlobalIdeal.map (algebraMap R B) ≤ RingHom.ker η)
    (f : M →ₗ[A₀] A₀) (z : M) :
    η (algebraMap A₀ B (f z)) = 0 := by
  let d := (TensorProduct.AlgebraTensorModule.rid A₀ B B).toLinearMap.comp (f.baseChange B)
  let F := d.comp eM.symm.toLinearMap
  have hz := newtonCentreIdeal_linearMap_mem_afterEtale F (eM ((1 : B) ⊗ₜ[A₀] z))
  have h := hη hz
  change η (F (eM ((1 : B) ⊗ₜ[A₀] z))) = 0 at h
  simpa [F,d,LinearMap.baseChange_tmul,Algebra.smul_def] using h

#print axioms newtonCentreIdeal_linearMap_mem_afterEtale
#print axioms readout_zero_of_newtonCentreIdeal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

import MumfordUpstream.FiniteJetCenterSpecialization

/-! Powers of a transported finite-order center are transported by the same map. -/

namespace Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {R : Type*} [CommRing R] (I J : Ideal R) (φ : R →+* R)

theorem ideal_comap_pow_of_equiv {R : Type*} [CommRing R] (e : R ≃+* R) (A : Ideal R) (n : ℕ) :
    (A.comap e.toRingHom)^n = (A^n).comap e.toRingHom := by
  have h (B : Ideal R) : B.comap e.toRingHom = B.map e.symm.toRingHom := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
    change e x ∈ B ↔ ∃ y, y ∈ B ∧ e.symm y = x
    constructor
    · intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [e.apply_symm_apply]
  rw [h A,h (A^n),Ideal.map_pow]

/-- The higher Rees powers are controlled by the inverse on the finite
jet of corresponding order. -/
theorem tangentCenter_comap_pow (h : ∀ x, φ x - x ∈ I^2) (n : ℕ)
    (hJ : I^n ≤ J) (m : ℕ) : (J.comap φ)^m = (J^m).comap φ := by
  let q := Ideal.Quotient.mk (I^(n*m))
  let e := finiteJetAutomorphism I φ h (n*m)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hComm : q.comp φ = e.toRingHom.comp q := by
    apply RingHom.ext
    intro x
    exact (finiteJetAutomorphism_mk I φ h (n*m) x).symm
  have hIJ : I^(n*m) ≤ J^m := by
    rw [pow_mul]
    exact pow_le_pow_left' hJ m
  have hIK : I^(n*m) ≤ (J.comap φ)^m := by
    rw [pow_mul]
    apply pow_le_pow_left' _ m
    intro x hx
    exact hJ ((of_tangent_mem_pow_iff I φ h n x).mpr hx)
  have hIC : I^(n*m) ≤ (J^m).comap φ := by
    intro x hx
    exact hIJ ((of_tangent_mem_pow_iff I φ h (n*m) x).mpr hx)
  have hm : ((J.comap φ)^m).map q = ((J^m).comap φ).map q := by
    rw [Ideal.map_pow,tangentCenter_map_comap_specialization I φ J h n hJ q hq e.toRingHom hComm,
      ideal_comap_pow_of_equiv,← Ideal.map_pow,
      tangentCenter_map_comap_specialization I φ (J^m) h (n*m) hIJ q hq e.toRingHom hComm]
  have hKer : RingHom.ker q = I^(n*m) := Ideal.mk_ker
  have hL : (((J.comap φ)^m).map q).comap q = (J.comap φ)^m := by
    rw [Ideal.comap_map_of_surjective q hq,← RingHom.ker_eq_comap_bot,hKer,sup_eq_left.mpr hIK]
  have hR : (((J^m).comap φ).map q).comap q = (J^m).comap φ := by
    rw [Ideal.comap_map_of_surjective q hq,← RingHom.ker_eq_comap_bot,hKer,sup_eq_left.mpr hIC]
  rw [← hL,← hR,hm]

/-- The corrected quotient is isomorphic to the original finite-order
quotient through the actual tangent substitution. -/
def tangentCenterQuotientEquiv (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (hJ : I^n ≤ J) :
    R ⧸ J.comap φ ≃+* R ⧸ J := by
  let f := (Ideal.Quotient.mk J).comp φ
  let g : R ⧸ J.comap φ →+* R ⧸ J := Ideal.Quotient.lift _ f fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  refine RingEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (φ a) = Ideal.Quotient.mk J (φ b) at hxy
    apply Ideal.Quotient.eq.mpr
    change φ (a-b) ∈ J
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hxy
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t,ht⟩ := of_tangent_preimage_jet I φ h n x
    exact ⟨Ideal.Quotient.mk _ t,Ideal.Quotient.eq.mpr (hJ ht)⟩

theorem tangentCenterQuotientEquiv_mk (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (hJ : I^n ≤ J) (x : R) :
    tangentCenterQuotientEquiv I J φ h n hJ (Ideal.Quotient.mk (J.comap φ) x) = Ideal.Quotient.mk J (φ x) := rfl

#print axioms tangentCenter_comap_pow
#print axioms tangentCenterQuotientEquiv_mk

end
end Mumford.Cubic.Toric

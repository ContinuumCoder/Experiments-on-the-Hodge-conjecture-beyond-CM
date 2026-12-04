import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A polynomial coordinate change tangent to the identity induces
an automorphism on each finite neighborhood of the origin. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 5200000

section Ring

variable {R : Type*} [CommRing R] (I : Ideal R) (φ : R →+* R)

theorem of_tangent_raise_order (h : ∀ x, φ x - x ∈ I^2) :
    ∀ n : ℕ, ∀ x ∈ I^n, φ x - x ∈ I^(n+1) := by
  have hOne (x : R) : φ x - x ∈ I := Ideal.pow_le_self (by decide : 2 ≠ 0) (h x)
  intro n
  induction n with
  | zero =>
    intro x _
    simpa using hOne x
  | succ n ih =>
    let J : Ideal R := {
      carrier := {x | x ∈ I^(n+1) ∧ φ x - x ∈ I^(n+2)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        refine ⟨Ideal.add_mem _ hx.1 hy.1,?_⟩
        have he : φ (x+y) - (x+y) = (φ x-x) + (φ y-y) := by rw [map_add]; ring
        rw [he]
        exact Ideal.add_mem _ hx.2 hy.2
      smul_mem' := by
        intro r x hx
        change r*x ∈ I^(n+1) ∧ φ (r*x) - r*x ∈ I^(n+2)
        refine ⟨Ideal.mul_mem_left _ _ hx.1,?_⟩
        have he : φ (r*x) - r*x = φ r*(φ x-x) + (φ r-r)*x := by rw [map_mul]; ring
        have hm : I*I^(n+1) = I^(n+2) := by rw [mul_comm,← pow_succ]
        rw [he]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx.2) (hm ▸ Ideal.mul_mem_mul (hOne r) hx.1) }
    have hLe : I^(n+1) ≤ J := by
      rw [pow_succ]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      change x*y ∈ I^(n+1) ∧ φ (x*y) - x*y ∈ I^(n+2)
      have hyφ : φ y ∈ I := by
        have hAdd := Ideal.add_mem I (hOne y) hy
        rwa [sub_add_cancel] at hAdd
      refine ⟨(pow_succ I n).symm ▸ Ideal.mul_mem_mul hx hy,?_⟩
      have he : φ (x*y) - x*y = (φ x-x)*φ y + x*(φ y-y) := by rw [map_mul]; ring
      rw [he]
      exact Ideal.add_mem _ ((pow_succ I (n+1)).symm ▸ Ideal.mul_mem_mul (ih x hx) hyφ)
        ((pow_add I n 2).symm ▸ Ideal.mul_mem_mul hx (h y))
    intro x hx
    exact (show x ∈ J from hLe hx).2

theorem of_tangent_map_pow (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) :
    (I^n).map φ ≤ I^n := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hDiff := of_tangent_raise_order I φ h n x hx
  have hAdd := Ideal.add_mem (I^n) (Ideal.pow_le_pow_right (Nat.le_succ n) hDiff) hx
  rwa [sub_add_cancel] at hAdd

theorem of_tangent_mem_pow_iff (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (x : R) :
    φ x ∈ I^n ↔ x ∈ I^n := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      intro hx
      have hx' := ih (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      have hd := of_tangent_raise_order I φ h n x hx'
      have hh := Ideal.sub_mem (I^(n+1)) hx hd
      convert hh using 1
      ring
  · intro hx
    exact of_tangent_map_pow I φ h n (Ideal.mem_map_of_mem φ hx)

theorem of_tangent_preimage_jet (h : ∀ x, φ x - x ∈ I^2) :
    ∀ n : ℕ, ∀ f : R, ∃ g : R, φ g - f ∈ I^n := by
  intro n
  induction n with
  | zero => intro f; exact ⟨0,by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨g,hg⟩ := ih f
    let e := φ g - f
    have hNew := (I^(n+1)).neg_mem (of_tangent_raise_order I φ h n e hg)
    refine ⟨g-e,?_⟩
    have hEq : φ (g-e) - f = -(φ e-e) := by
      rw [map_sub]
      simp [e]
      ring
    rwa [hEq]

/-- The induced map on every truncated neighborhood is a ring
automorphism, even if the original polynomial map is not invertible. -/
def finiteJetAutomorphism (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) : (R ⧸ I^n) ≃+* (R ⧸ I^n) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap (I^n) φ (Ideal.map_le_iff_le_comap.mp (of_tangent_map_pow I φ h n)))
    ⟨by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk,Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((of_tangent_mem_pow_iff I φ h n r).mp hx),
      by
        intro x
        obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨g,hg⟩ := of_tangent_preimage_jet I φ h n f
        exact ⟨Ideal.Quotient.mk (I^n) g,Ideal.Quotient.eq.mpr hg⟩⟩

theorem finiteJetAutomorphism_mk (h : ∀ x, φ x - x ∈ I^2) (n : ℕ) (f : R) :
    finiteJetAutomorphism I φ h n (Ideal.Quotient.mk (I^n) f) =
      Ideal.Quotient.mk (I^n) (φ f) := rfl

end Ring

section Polynomial

open MvPolynomial

variable {K σ : Type*} [CommRing K]

def quadraticSubstitution (D : σ → MvPolynomial σ K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => X i + D i)

theorem quadraticSubstitution_sub_mem (D : σ → MvPolynomial σ K)
    (hD : ∀ i, D i ∈ (idealOfVars σ K)^2) (p : MvPolynomial σ K) :
    quadraticSubstitution D p - p ∈ (idealOfVars σ K)^2 := by
  let q := Ideal.Quotient.mk ((idealOfVars σ K)^2)
  have h : q.comp (quadraticSubstitution D).toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [quadraticSubstitution]
    · intro i
      change q (quadraticSubstitution D (X i)) = q (X i)
      have hd : q (D i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hD i)
      rw [quadraticSubstitution,aeval_X,map_add,hd,add_zero]
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun h p)

def quadraticSubstitutionJet (D : σ → MvPolynomial σ K)
    (hD : ∀ i, D i ∈ (idealOfVars σ K)^2) (n : ℕ) :
    (MvPolynomial σ K ⧸ (idealOfVars σ K)^n) ≃+* (MvPolynomial σ K ⧸ (idealOfVars σ K)^n) :=
  finiteJetAutomorphism (idealOfVars σ K) (quadraticSubstitution D).toRingHom
    (quadraticSubstitution_sub_mem D hD) n

end Polynomial

#print axioms finiteJetAutomorphism
#print axioms quadraticSubstitutionJet

end
end Mumford.Cubic.Toric

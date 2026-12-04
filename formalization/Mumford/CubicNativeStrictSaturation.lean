import Mumford.CubicNativePrincipalConormal
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Localization.Away.Basic

/-! A regular boundary parameter modulo the strict equation prevents
extra components in the scheme-theoretic closure from its complement. -/

namespace Mumford.Cubic

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A]

theorem principalQuotient_regular_of_prime {g t : A} [IsDomain A] (ht : Prime t) (h : ¬ t ∣ g) :
    IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t) := by
  rw [isRegular_iff_mem_nonZeroDivisors]
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  have htProd : t ∣ g * b := hb ▸ dvd_mul_left t a
  obtain ⟨c,hc⟩ := (ht.dvd_mul.mp htProd).resolve_left h
  have ha : a = g*c := mul_right_cancel₀ ht.ne_zero (by rw [hb,hc]; ring)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c,ha⟩)

abbrev hypersurfaceOpenRing (g t : A) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)

def hypersurfaceOpenRingMap (g t : A) : A →+* hypersurfaceOpenRing g t :=
  (algebraMap (hypersurfaceRing g) (hypersurfaceOpenRing g t)).comp (Ideal.Quotient.mk _)

theorem hypersurfaceOpenRingMap_ker (g t : A)
    (ht : IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)) :
    RingHom.ker (hypersurfaceOpenRingMap g t) = Ideal.span ({g} : Set A) := by
  have hinj : Function.Injective (algebraMap (hypersurfaceRing g) (hypersurfaceOpenRing g t)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp ht))
  ext a
  change algebraMap (hypersurfaceRing g) (hypersurfaceOpenRing g t)
    (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) a) = 0 ↔ _
  rw [← map_zero (algebraMap (hypersurfaceRing g) (hypersurfaceOpenRing g t)), hinj.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

private theorem specMapKerTop {B : Type} [CommRing B] (f : A →+* B) :
    RingHom.ker (Spec.map (CommRingCat.ofHom f)).appTop.hom =
      (RingHom.ker f).comap (Scheme.ΓSpecIso (.of A)).hom.hom := by
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe,Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp,Scheme.ΓSpecIso_naturality,RingHom.comap_ker]
  rfl

def hypersurfaceOpenInAmbient (g t : A) :
    Spec (CommRingCat.of (hypersurfaceOpenRing g t)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (hypersurfaceOpenRingMap g t))

def hypersurfaceInAmbient (g : A) : Spec (CommRingCat.of (hypersurfaceRing g)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({g} : Set A))))

theorem hypersurfaceOpenInAmbient_ker (g t : A)
    (ht : IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)) :
    (hypersurfaceOpenInAmbient g t).ker = (hypersurfaceInAmbient g).ker := by
  apply Scheme.IdealSheafData.equivOfIsAffine.injective
  change (hypersurfaceOpenInAmbient g t).ker.ideal ⟨⊤,isAffineOpen_top _⟩ =
    (hypersurfaceInAmbient g).ker.ideal ⟨⊤,isAffineOpen_top _⟩
  rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
  change RingHom.ker (hypersurfaceOpenInAmbient g t).appTop.hom =
    RingHom.ker (hypersurfaceInAmbient g).appTop.hom
  rw [hypersurfaceOpenInAmbient,hypersurfaceInAmbient,specMapKerTop,specMapKerTop,
    hypersurfaceOpenRingMap_ker g t ht,Ideal.mk_ker]

def hypersurfaceOpenImageIso (g t : A)
    (ht : IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)) :
    (hypersurfaceOpenInAmbient g t).image ≅ Spec (CommRingCat.of (hypersurfaceRing g)) := by
  haveI : IsClosedImmersion (hypersurfaceInAmbient g) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact (eqToIso (congrArg Scheme.IdealSheafData.subscheme (hypersurfaceOpenInAmbient_ker g t ht))).trans
    (asIso (hypersurfaceInAmbient g).toImage).symm

theorem mem_hypersurfaceOpenRingMap_ker_iff (g t a : A) :
    a ∈ RingHom.ker (hypersurfaceOpenRingMap g t) ↔ ∃ n : ℕ, g ∣ t^n * a := by
  let B := hypersurfaceRing g
  let C := hypersurfaceOpenRing g t
  let π : A →+* B := Ideal.Quotient.mk (Ideal.span ({g} : Set A))
  change algebraMap B C (π a) = 0 ↔ _
  rw [← map_zero (algebraMap B C)]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (π t) h
    rw [mul_zero, ← map_pow, ← map_mul] at hn
    exact ⟨n,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hn)⟩
  · rintro ⟨n,hn⟩
    apply (IsLocalization.eq_iff_exists (Submonoid.powers (π t)) C).mpr
    refine ⟨⟨(π t)^n,⟨n,rfl⟩⟩,?_⟩
    change (π t)^n * π a = (π t)^n * 0
    rw [mul_zero, ← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hn)

theorem hypersurfaceOpenRingMap_factor_ker (g m t : A) (n : ℕ) (h : m ∣ t^n) :
    RingHom.ker (hypersurfaceOpenRingMap (m*g) t) =
      RingHom.ker (hypersurfaceOpenRingMap g t) := by
  ext a
  rw [mem_hypersurfaceOpenRingMap_ker_iff,mem_hypersurfaceOpenRingMap_ker_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(dvd_mul_left g m).trans hj⟩
  · rintro ⟨j,⟨b,hb⟩⟩
    obtain ⟨c,hc⟩ := h
    refine ⟨n+j,c*b,?_⟩
    rw [pow_add,mul_assoc,hb,hc] <;> ring

theorem hypersurfaceOpenInAmbient_factor_ker (g m t : A) (n : ℕ) (h : m ∣ t^n) :
    (hypersurfaceOpenInAmbient (m*g) t).ker = (hypersurfaceOpenInAmbient g t).ker := by
  apply Scheme.IdealSheafData.equivOfIsAffine.injective
  change (hypersurfaceOpenInAmbient (m*g) t).ker.ideal ⟨⊤,isAffineOpen_top _⟩ =
    (hypersurfaceOpenInAmbient g t).ker.ideal ⟨⊤,isAffineOpen_top _⟩
  rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
  change RingHom.ker (hypersurfaceOpenInAmbient (m*g) t).appTop.hom =
    RingHom.ker (hypersurfaceOpenInAmbient g t).appTop.hom
  rw [hypersurfaceOpenInAmbient,hypersurfaceOpenInAmbient,specMapKerTop,specMapKerTop,
    hypersurfaceOpenRingMap_factor_ker g m t n h]

def hypersurfaceOpenImageFactorIso (g m t : A) (n : ℕ) (h : m ∣ t^n)
    (ht : IsRegular (Ideal.Quotient.mk (Ideal.span ({g} : Set A)) t)) :
    (hypersurfaceOpenInAmbient (m*g) t).image ≅ Spec (CommRingCat.of (hypersurfaceRing g)) :=
  (eqToIso (congrArg Scheme.IdealSheafData.subscheme (hypersurfaceOpenInAmbient_factor_ker g m t n h))).trans
    (hypersurfaceOpenImageIso g t ht)

#print axioms hypersurfaceOpenImageIso
#print axioms hypersurfaceOpenImageFactorIso

end
end Mumford.Cubic

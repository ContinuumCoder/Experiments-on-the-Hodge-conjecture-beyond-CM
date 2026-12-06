import MumfordUpstream.RelativeHypersurfaceSmoothPoint
import OAI.AlgebraicGeometry.Resolution.Blowups.Quotient.LocalizedConormal
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Inverting an ambient function restricts the scheme-theoretic hypersurface to that principal open. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Resolution.Blowups.Quotient.LocalizedConormal.Construction

noncomputable section

variable {R : Type} [CommRing R]

abbrev quotientSingleton (g : R) := R ⧸ Ideal.span {g}

abbrev quotientLocalization (f g : R) := quotientSingleton (algebraMap R (Localization.Away f) g)

def quotientLocalizationMap (f g : R) : quotientSingleton g →+* quotientLocalization f g :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap R (Localization.Away f))) (by
    change Ideal.span {g} ≤ RingHom.ker ((Ideal.Quotient.mk _).comp (algebraMap R (Localization.Away f)))
    rw [Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)))

@[simp] theorem quotientLocalizationMap_mk (f g a : R) :
    quotientLocalizationMap f g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap R _ a) := rfl

theorem quotientLocalizationMap_openImmersion (f g : R) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (quotientLocalizationMap f g))) := by
  let A := Localization.Away f
  let I := Ideal.span {g}
  let J := Ideal.span {algebraMap R A g}
  have hI : I.map (algebraMap R A) = J := by rw [Ideal.map_span,Set.image_singleton]
  let T := A ⧸ I.map (algebraMap R A)
  let e : T ≃+* A ⧸ J := Ideal.quotEquivOfEq hI
  let : IsLocalization.Away (Ideal.Quotient.mk I f) T := quotient_extended_ideal_isLocalizationAway f I
  let k := Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) T))
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hE : quotientLocalizationMap f g = e.toRingHom.comp (algebraMap (R ⧸ I) T) := by
    apply RingHom.ext
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let : IsOpenImmersion k := IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk I f)
  let : IsIso j := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  rw [hE,CommRingCat.ofHom_comp,Spec.map_comp]
  exact (inferInstance : IsOpenImmersion (j ≫ k))

/-- A geometric point at which the inverted element has nonzero value
has the exact lifted character on the corresponding principal open. -/
theorem exists_quotientLocalizationPoint {K : Type} [Field K] (f g : R)
    (p : quotientSingleton g →+* K) (hf : p (Ideal.Quotient.mk _ f) ≠ 0) :
    ∃ q : quotientLocalization f g →+* K, q.comp (quotientLocalizationMap f g) = p := by
  let η := p.comp (Ideal.Quotient.mk (Ideal.span {g}))
  let u : Localization.Away f →+* K := IsLocalization.Away.lift (g := η) f (isUnit_iff_ne_zero.mpr hf)
  let q : quotientLocalization f g →+* K := Ideal.Quotient.lift _ u (by
    change Ideal.span {algebraMap R (Localization.Away f) g} ≤ RingHom.ker u
    rw [Ideal.span_singleton_le_iff_mem]
    apply RingHom.mem_ker.mpr
    change u (algebraMap R (Localization.Away f) g) = 0
    rw [IsLocalization.Away.lift_eq]
    change p (Ideal.Quotient.mk _ g) = 0
    have h : Ideal.Quotient.mk (Ideal.span {g}) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h,map_zero])
  refine ⟨q,?_⟩
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change u (algebraMap R (Localization.Away f) a) = η a
  exact IsLocalization.Away.lift_eq f _ a

#print axioms quotientLocalizationMap_openImmersion
#print axioms exists_quotientLocalizationPoint

end
end MumfordUpstream

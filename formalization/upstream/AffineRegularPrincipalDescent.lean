import Mumford.RegularPrincipalIdealDescent
import MumfordUpstream.AffineSchemeImageFlatBaseChange
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.QuotientBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! On a noetherian integral affine chart, regular principal equations
over a flat covering chart descend to principal opens at its image. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private def affineIdealOfSchemeIdeal {R : CommRingCat.{0}} (I : (Spec R).IdealSheafData) : Ideal R :=
  (I.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom

private theorem affineIdealOfSchemeIdeal_specQuotient {R : CommRingCat.{0}} (J : Ideal R) :
    affineIdealOfSchemeIdeal (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker = J := by
  rw [affineIdealOfSchemeIdeal, Scheme.Hom.ker_apply]
  change (RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom).map _ = _
  let f := (Scheme.ΓSpecIso R).hom.hom
  have hk : RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom = J.comap f :=
    (specMapKerTop (Ideal.Quotient.mk J)).trans (congrArg (Ideal.comap f) Ideal.mk_ker)
  exact (congrArg (Ideal.map f) hk).trans
    (Ideal.map_comap_of_surjective f (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).surjective _)

private theorem schemeIdeal_eq_affineQuotient {R : CommRingCat.{0}} (I : (Spec R).IdealSheafData) :
    I = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (affineIdealOfSchemeIdeal I)))).ker := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let E := Scheme.IdealSheafData.equivOfIsAffine.toEquiv.trans e.idealComapOrderIso.symm.toEquiv
  apply E.injective
  exact (affineIdealOfSchemeIdeal_specQuotient (affineIdealOfSchemeIdeal I)).symm

/-- Equality of the actual affine closed subschemes gives equality of
the two quotient ideals in their coordinate ring. -/
theorem affineQuotientIdeal_injective {R : CommRingCat.{0}} {I J : Ideal R}
    (h : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker) : I = J := by
  simpa only [affineIdealOfSchemeIdeal_specQuotient] using congrArg affineIdealOfSchemeIdeal h

theorem affineIdeal_regularPrincipal_from_flatChart
    {R S : CommRingCat.{0}} [IsDomain R] [IsNoetherianRing R]
    (I : (Spec R).IdealSheafData) (v : R ⟶ S) [Flat (Spec.map v)]
    (q : Spec S) (t : S) (ht : IsRegular t)
    (hI : I.comap (Spec.map v) = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker) :
    ∃ U : (Spec R).affineOpens, Spec.map v q ∈ U.1 ∧
      ∃ t : Γ(Spec R, U.1), IsRegular t ∧ I.ideal U = Ideal.span {t} := by
  let J := affineIdealOfSchemeIdeal I
  let : Algebra R S := v.hom.toAlgebra
  let : Module.Flat R S := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := v)).mp inferInstance)
  have hJ : J.map (algebraMap R S) = Ideal.span {t} := by
    have hE := (schemeIdeal_eq_affineQuotient I)
    change I = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker at hE
    rw [hE, show Spec.map v = Spec.map (CommRingCat.ofHom (algebraMap R S)) from rfl,
      Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap (S := S) J] at hI
    simpa only [affineIdealOfSchemeIdeal_specQuotient] using congrArg affineIdealOfSchemeIdeal hI
  let qI := (show PrimeSpectrum S from q).asIdeal
  let p : Ideal R := qI.comap (algebraMap R S)
  let : qI.IsPrime := (show PrimeSpectrum S from q).isPrime
  let : p.IsPrime := Ideal.comap_isPrime (algebraMap R S) qI
  let : qI.LiesOver p := ⟨rfl⟩
  obtain ⟨z, hz, hZ⟩ := Mumford.regularPrincipalIdeal_atPrime_of_flat J t ht hJ qI p
  obtain ⟨d, hd, a, ha, hD⟩ := Mumford.regularPrincipalIdeal_exists_neighbourhood
    J (IsNoetherian.noetherian J) p z hz hZ
  let U : (Spec R).affineOpens := ⟨PrimeSpectrum.basicOpen d, IsAffineOpen.Spec_basicOpen (R := R) d⟩
  let L := Γ(Spec R, U.1)
  let e := IsLocalization.algEquiv (.powers d) (Localization.Away d) L
  let f := algebraMap R L
  let t' := f a
  have eqf : e.toRingHom.comp (algebraMap R (Localization.Away d)) = f :=
    RingHom.ext e.commutes
  have hUl : J.map f = Ideal.span {t'} := by
    have h := congrArg (Ideal.map e.toRingHom) hD
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, eqf] at h
    exact h.trans (congrArg (fun x : L => Ideal.span {x}) (e.commutes a))
  have hJU : J.map f = I.ideal U := by
    let ρ := (Spec R).presheaf.map U.1.leTop.op
    have hΓ : (Scheme.ΓSpecIso R).hom ≫ CommRingCat.ofHom f = ρ := by
      rw [show CommRingCat.ofHom f = (Scheme.ΓSpecIso R).inv ≫ ρ from rfl, Iso.hom_inv_id_assoc]
    change ((I.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom).map f = _
    rw [Ideal.map_map]
    change (I.ideal ⟨⊤, isAffineOpen_top _⟩).map ((Scheme.ΓSpecIso R).hom ≫ CommRingCat.ofHom f).hom = _
    rw [hΓ]
    exact I.map_ideal (U := U) (V := ⟨⊤, isAffineOpen_top _⟩) (le_top : U.1 ≤ ⊤)
  have ht' : IsRegular t' := by
    let : Module.Flat R L := IsLocalization.flat L (.powers d)
    have hreg : IsRegular a := ⟨fun _ _ he => mul_left_cancel₀ ha he, fun _ _ he => mul_right_cancel₀ ha he⟩
    exact Mumford.isRegular_algebraMap_of_flat hreg
  exact ⟨U, hd, t', ht', hJU.symm.trans hUl⟩

theorem regularPrincipalIdeal_transport_openImmersion
    {X Y : Scheme} (I : X.IdealSheafData) (i : Y ⟶ X) [IsOpenImmersion i]
    (U : Y.affineOpens) {x : Y} (hx : x ∈ U.1) (t : Γ(Y, U.1))
    (ht : IsRegular t) (hI : (I.comap i).ideal U = Ideal.span {t}) :
    ∃ V : X.affineOpens, i x ∈ V.1 ∧
      ∃ t' : Γ(X, V.1), IsRegular t' ∧ I.ideal V = Ideal.span {t'} := by
  let V : X.affineOpens := ⟨i ''ᵁ U.1, U.2.image_of_isOpenImmersion i⟩
  let e := i.appIso U.1
  have h : (I.ideal V).comap e.inv.hom = Ideal.span {t} :=
    (I.ideal_comap_of_isOpenImmersion i U).symm.trans hI
  have hE := congrArg (Ideal.map e.inv.hom) h
  rw [Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).surjective,
    Ideal.map_span, Set.image_singleton] at hE
  exact ⟨V, ⟨x, hx, rfl⟩, e.inv t,
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      e.commRingCatIsoToRingEquiv.symm t ht, hE⟩

#print axioms affineIdeal_regularPrincipal_from_flatChart
#print axioms affineQuotientIdeal_injective
#print axioms regularPrincipalIdeal_transport_openImmersion

end
end MumfordUpstream

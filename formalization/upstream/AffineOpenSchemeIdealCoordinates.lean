import MumfordUpstream.AffineRegularPrincipalDescent
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Reading back an actual open immersion in its affine-ring coordinates. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev quotientIdeal {R : CommRingCat.{0}} (J : Ideal R) : (Spec R).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker

private def affineIdeal {R : CommRingCat.{0}} (I : (Spec R).IdealSheafData) : Ideal R :=
  (I.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom

private theorem affineIdeal_quotient {R : CommRingCat.{0}} (J : Ideal R) : affineIdeal (quotientIdeal J) = J := by
  rw [affineIdeal, Scheme.Hom.ker_apply]
  change (RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom).map _ = _
  let f := (Scheme.ΓSpecIso R).hom.hom
  have hk : RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom = J.comap f :=
    (specMapKerTop (Ideal.Quotient.mk J)).trans (congrArg (Ideal.comap f) Ideal.mk_ker)
  exact (congrArg (Ideal.map f) hk).trans
    (Ideal.map_comap_of_surjective f (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).surjective _)

private theorem eq_quotientIdeal_of_affineIdeal_eq {R : CommRingCat.{0}} (I : (Spec R).IdealSheafData)
    (J : Ideal R) (h : affineIdeal I = J) : I = quotientIdeal J := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let E := Scheme.IdealSheafData.equivOfIsAffine.toEquiv.trans e.idealComapOrderIso.symm.toEquiv
  apply E.injective
  exact h.trans (affineIdeal_quotient J).symm

/-- Pulling back to the spectrum of the sections of an affine open recovers
the ordinary quotient by the ideal of sections on that open. -/
theorem ideal_comap_fromSpec_eq_affineQuotient {X : Scheme.{0}} (V : X.affineOpens)
    (I : X.IdealSheafData) : I.comap V.2.fromSpec = quotientIdeal (I.ideal V) := by
  let R := Γ(X,V.1)
  let j : Spec R ⟶ X := V.2.fromSpec
  let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let W : X.affineOpens := ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
  have hW : W.1 = V.1 := by
    change j ''ᵁ ⊤ = V.1
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact V.2.opensRange_fromSpec
  let e := j.appIso U.1
  let s : Γ(X,V.1) ⟶ Γ(X,W.1) := X.presheaf.map (eqToHom hW).op
  have he : s ≫ e.hom = (Scheme.ΓSpecIso R).inv := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    change j.appLE V.1 ⊤ V.2.fromSpec_preimage_self.ge = _
    rw [Scheme.Hom.appLE, V.2.fromSpec_app_self, Category.assoc]
    rfl
  have hi : (I.comap j).ideal U = (I.ideal W).comap e.inv.hom :=
    I.ideal_comap_of_isOpenImmersion j U
  have hs : Ideal.map s.hom (I.ideal V) = I.ideal W := by
    change Ideal.map (X.presheaf.map (homOfLE hW.le).op).hom (I.ideal V) = _
    exact I.map_ideal hW.le
  have hInv : (I.ideal W).comap e.inv.hom = (I.ideal W).map e.hom.hom :=
    (Ideal.map_symm e.symm.commRingCatIsoToRingEquiv).symm
  apply eq_quotientIdeal_of_affineIdeal_eq
  change ((I.comap j).ideal U).map (Scheme.ΓSpecIso R).hom.hom = I.ideal V
  rw [hi, hInv, ← hs, Ideal.map_map, Ideal.map_map]
  change Ideal.map ((s ≫ e.hom) ≫ (Scheme.ΓSpecIso R).hom).hom _ = _
  rw [he, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

/-- The support of the affine quotient ideal is its ordinary zero locus. -/
theorem affineQuotientIdeal_support {R : CommRingCat.{0}} (J : Ideal R) :
    ((quotientIdeal J).support : Set (Spec R)) = PrimeSpectrum.zeroLocus (J : Set R) := by
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  change (f.ker.support : Set (Spec R)) = _
  rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

#print axioms ideal_comap_fromSpec_eq_affineQuotient
#print axioms affineQuotientIdeal_support

end
end MumfordUpstream

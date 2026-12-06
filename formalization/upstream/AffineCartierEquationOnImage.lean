import MumfordUpstream.AlgebraicAffineCartierSections
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealPullbackIso

/-! A Cartesian affine equation yields the same Cartier generator
in the ring of the actual ambient open image. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

theorem affineCartierEquationOnImage_kernel
    {A : Type} [CommRing A] [Algebra ℂ A] {X D : Scheme.{0}} (c : D ⟶ X) [QuasiCompact c]
    (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (t : A)
    (j : Spec (.of (A ⧸ Ideal.span {t})) ⟶ D)
    (H : IsPullback (affineDivisorSchemeInclusion A t) j f c) :
    let U : X.affineOpens := ⟨f ''ᵁ ⊤,(isAffineOpen_top (Spec (.of A))).image_of_isOpenImmersion f⟩
    let e := (f.appIso ⊤).commRingCatIsoToRingEquiv.trans (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    RingHom.ker (c.app U.1).hom = Ideal.span {e.symm t} := by
  intro U e
  let d := affineDivisorSchemeInclusion A t
  let V : (Spec (.of A)).affineOpens := ⟨⊤,isAffineOpen_top (Spec (.of A))⟩
  let E := (f.appIso V.1).commRingCatIsoToRingEquiv
  let I := c.ker.ideal U
  have hI : d.ker.ideal V = Ideal.span {affineTopEquation A t} :=
    (Scheme.Hom.ker_apply d V).trans (affineTopConormalIdeal_principal A t)
  have hJ : d.ker.ideal V = I.comap E.symm := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion c d j f H V
  have hMap : I = Ideal.map E.symm (d.ker.ideal V) :=
    (Ideal.map_comap_of_surjective E.symm E.symm.surjective I).symm.trans
      (congrArg (Ideal.map E.symm) hJ.symm)
  refine (Scheme.Hom.ker_apply c U).symm.trans (hMap.trans ?_)
  rw [hI,Ideal.map_span,Set.image_singleton]
  rfl

theorem affineCartierEquationOnImage_regular
    {A : Type} [CommRing A] {X : Scheme.{0}} (f : Spec (.of A) ⟶ X) [IsOpenImmersion f]
    (t : A) (ht : IsRegular t) :
    let e := (f.appIso ⊤).commRingCatIsoToRingEquiv.trans (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    IsRegular (e.symm t) := by
  intro e
  constructor
  · intro a b h
    apply e.injective
    apply ht.left
    simpa only [map_mul,RingEquiv.apply_symm_apply] using congrArg e h
  · intro a b h
    apply e.injective
    apply ht.right
    simpa only [map_mul,RingEquiv.apply_symm_apply] using congrArg e h

#print axioms affineCartierEquationOnImage_kernel
#print axioms affineCartierEquationOnImage_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

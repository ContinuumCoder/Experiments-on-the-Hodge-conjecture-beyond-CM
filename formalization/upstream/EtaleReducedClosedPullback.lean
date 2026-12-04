import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.Field

/-! Reduced closed subschemes commute with étale pullback over a
locally Noetherian scheme. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

/-- The reduction argument of the pinned OAI étale comparison needs only
the geometric fibers and the flat reducedness criterion. -/
private theorem etaleSource_isReduced {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Etale f] [IsReduced Y] [IsLocallyNoetherian Y] : IsReduced X := by
  have : GeometricallyReduced f := by
    constructor
    intro k _ _ Z _ p hcart
    haveI : Etale p := MorphismProperty.of_isPullback hcart inferInstance
    have hred (i : Z.affineCover.I₀) : IsReduced (Z.affineCover.X i) := by
      let R := Γ(Z.affineCover.X i, ⊤)
      let q := Z.affineCover.f i ≫ p
      haveI : Etale q := inferInstanceAs (Etale (Z.affineCover.f i ≫ p))
      let α : k →+* R := q.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
      have hi : Function.Surjective (Scheme.ΓSpecIso (.of k)).inv.hom :=
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
      letI : Algebra k R := α.toAlgebra
      haveI : Algebra.FormallyUnramified k R := RingHom.FormallyUnramified.comp
        (RingHom.FormallyUnramified.of_surjective hi)
        (HasRingHomProperty.appTop (P := @FormallyUnramified) q inferInstance)
      haveI : Algebra.FiniteType k R := (RingHom.finiteType_algebraMap).mp
        ((HasRingHomProperty.appTop (P := @LocallyOfFiniteType) q inferInstance).comp
          (RingHom.FiniteType.of_surjective _ hi))
      haveI : _root_.IsReduced R := Algebra.FormallyUnramified.isReduced_of_field k R
      exact isReduced_of_isAffine_isReduced (Z.affineCover.X i)
    letI := hred
    exact IsReduced.of_openCover Z Z.affineCover
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

private theorem closedSubschemeRadical_isReduced {Y : Scheme.{0}} (I : Y.IdealSheafData) :
    IsReduced I.radical.subscheme := by
  let Z := I.radical.subscheme
  let i := I.radical.subschemeι
  refine @isReduced_of_isReduced_stalk Z ?_
  intro z
  obtain ⟨a,y,hy⟩ := Y.affineCover.exists_eq (i z)
  let U : Y.affineOpens := ⟨(Y.affineCover.f a).opensRange,isAffineOpen_opensRange (Y.affineCover.f a)⟩
  have hzU : i z ∈ U.1 := ⟨y,hy⟩
  let V := i ⁻¹ᵁ U.1
  let z' : V.toScheme := ⟨z,hzU⟩
  haveI : IsAffine V.toScheme := U.2.preimage i
  have hKer : RingHom.ker (i.app U.1).hom = (I.ideal U).radical := by
    rw [← Scheme.Hom.ker_apply i U]
    change i.ker.ideal U = _
    rw [Scheme.IdealSheafData.ker_subschemeι,Scheme.IdealSheafData.radical_ideal]
  have hRad : (RingHom.ker (i.app U.1).hom).IsRadical := by
    rw [hKer]
    exact Ideal.radical_eq_iff.mp (Ideal.radical_idem _)
  haveI : _root_.IsReduced (Γ(Y,U.1) ⧸ RingHom.ker (i.app U.1).hom) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp hRad
  let e := (i.app U.1).hom.quotientKerEquivOfSurjective (i.app_surjective U.1 U.2)
  haveI : _root_.IsReduced Γ(Z,V) := isReduced_of_injective e.symm.toRingHom e.symm.injective
  haveI : _root_.IsReduced Γ(V.toScheme, ⊤) :=
    isReduced_of_injective V.topIso.hom.hom V.topIso.commRingCatIsoToRingEquiv.injective
  haveI : IsReduced V.toScheme := isReduced_of_isAffine_isReduced V.toScheme
  exact isReduced_of_injective (V.ι.stalkMap z').hom
    (asIso (V.ι.stalkMap z')).commRingCatIsoToRingEquiv.injective

private theorem ker_radical_of_reduced_source {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] [IsReduced X] : f.ker.radical = f.ker := by
  ext U x
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hx
    change (f.app U.1) (x^n) = 0 at hn
    change (f.app U.1) x = 0
    have hNil : IsNilpotent (show Γ(X,f ⁻¹ᵁ U.1) from (f.app U.1) x) :=
      ⟨n,by simpa only [map_pow] using hn⟩
    exact hNil.eq_zero
  · intro hx
    exact Ideal.le_radical hx

theorem idealSheaf_radical_comap_of_etale {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Etale f] (I : Y.IdealSheafData) :
    (I.comap f).radical = I.radical.comap f := by
  let Z := I.radical.subscheme
  let i := I.radical.subschemeι
  let p := pullback.snd f i
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  haveI : IsReduced Z := closedSubschemeRadical_isReduced I
  haveI : IsReduced (pullback f i) :=
    etaleSource_isReduced p
  haveI : IsReduced (I.radical.comap f).subscheme :=
    isReduced_of_isOpenImmersion (I.radical.comapIso f).hom
  calc
    _ = Scheme.IdealSheafData.vanishingIdeal (I.comap f).support :=
      Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal (I.radical.comap f).support := by
      rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap,
        Scheme.IdealSheafData.support_radical]
    _ = (I.radical.comap f).radical := Scheme.IdealSheafData.vanishingIdeal_support
    _ = _ := by
      rw [← Scheme.IdealSheafData.ker_subschemeι (I.radical.comap f)]
      exact ker_radical_of_reduced_source _

#print axioms idealSheaf_radical_comap_of_etale

end
end MumfordUpstream

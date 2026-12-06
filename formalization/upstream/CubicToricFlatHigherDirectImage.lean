import MumfordUpstream.CubicToricCoefficientFlat
import MumfordUpstream.LocalHigherDirectImage

/-! The higher direct image vanishings persist through flat affine
base change on the Newton side of the compact comparison. -/

namespace MumfordUpstream.CubicToricFlatHigherDirectImage

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.CubicToricCoefficientFlat
open OAI.AlgebraicGeometry.SheafCohomology.Cech

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]

private abbrev CohomologyZero {X : Scheme} (M : X.Modules) (n : ℕ) : Prop :=
  IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) n).obj ((SheafOfModules.toSheaf X.ringCatSheaf).obj M))

theorem rayHeight_flatPullback_restricted_cohomology {U : (Spec (CommRingCat.of B)).Opens}
    (H : IsPullback a b witnessNewtonToAmbient g) (hU : IsAffineOpen U)
    (k : RayHeight.RayHeight) (n : ℕ) (h : CohomologyZero (RayHeight.witnessToricCoefficientModule k) (n+1)) :
    CohomologyZero (((Scheme.Modules.pullback a).obj
      (RayHeight.witnessToricCoefficientModule k)).restrict (b ⁻¹ᵁ U).ι) (n+1) := by
  let j := (b ⁻¹ᵁ U).ι
  let M := RayHeight.witnessToricCoefficientModule k
  let N := (Scheme.Modules.pullback a).obj M
  let e := hU.isoSpec
  let b' := b ∣_ U ≫ e.hom
  let g' := e.inv ≫ U.ι ≫ g
  have H' : IsPullback (j ≫ a) b' witnessNewtonToAmbient g' := by
    refine ((isPullback_morphismRestrict b U).flip.paste_horiz H).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [j]
    · simp [b']
    · simp
    · simp [g']
  haveI : Flat g' := inferInstanceAs (Flat (e.inv ≫ U.ι ≫ g))
  have hN : CohomologyZero ((Scheme.Modules.pullback (j ≫ a)).obj M) (n+1) :=
    rayHeight_flatPullback_cohomology H' k n h
  let em : N.restrict j ≅ (Scheme.Modules.pullback (j ≫ a)).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app N ≪≫ (Scheme.Modules.pullbackComp j a).app M
  let F := (SheafOfModules.toSheaf (b ⁻¹ᵁ U).toScheme.ringCatSheaf) ⋙
    Sheaf.functorH (Opens.grothendieckTopology (b ⁻¹ᵁ U).toScheme) (n+1)
  exact hN.of_iso (F.mapIso em)

theorem rayHeight_flatPullback_higherDirectImage_zero
    (H : IsPullback a b witnessNewtonToAmbient g) (k : RayHeight.RayHeight) (n : ℕ)
    (h : CohomologyZero (RayHeight.witnessToricCoefficientModule k) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat b.base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj
        ((Scheme.Modules.pullback a).obj (RayHeight.witnessToricCoefficientModule k)))) := by
  apply LocalHigherDirectImage.higherDirectImage_isZero_of_basis _ _ PrimeSpectrum.isBasis_basic_opens n
  rintro _ ⟨r,rfl⟩
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (rayHeight_flatPullback_restricted_cohomology H (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of B) r)
      k n h)

theorem zeroPole_flatPullback_higherDirectImage_zero
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) (n : ℕ)
    (h : CohomologyZero (zeroPoleCoefficient k) (n+1)) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat b.base).rightDerived (n+1)).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  rayHeight_flatPullback_higherDirectImage_zero H (zeroPoleHeight k) n h

theorem zeroPole_flatPullback_higherDirectImage_one_zero
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat b.base).rightDerived 1).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  zeroPole_flatPullback_higherDirectImage_zero H k 0 (witnessToricZeroPoleCoefficient_H1_zero k)

theorem zeroPole_flatPullback_higherDirectImage_two_zero
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat b.base).rightDerived 2).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)))) :=
  zeroPole_flatPullback_higherDirectImage_zero H k 1 (witnessToricZeroPoleCoefficient_H2_zero k)

#print axioms zeroPole_flatPullback_higherDirectImage_one_zero
#print axioms zeroPole_flatPullback_higherDirectImage_two_zero

end
end MumfordUpstream.CubicToricFlatHigherDirectImage

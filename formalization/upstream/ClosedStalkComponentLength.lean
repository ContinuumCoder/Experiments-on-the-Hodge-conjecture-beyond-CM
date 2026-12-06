import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Closed.StalkPrime
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Stalk.Localization
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.SurjectiveQuotientBaseChange
import OAI.AlgebraicGeometry.Divisors.LineBundles.SurjectiveLocalizationKernel

/-! The localized module length of an actual closed subscheme equals
the length of its own stalk at the corresponding generalization. -/

namespace MumfordUpstream.ClosedStalkComponentLength

open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.Divisors.LineBundles.SurjectiveLocalizationKernel.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

theorem length_self_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let : Algebra R S := e.toRingHom.toAlgebra
  let eA : R ≃ₐ[R] S := { e with commutes' := fun _ => rfl }
  exact eA.toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective (R := S) (M := S) e.surjective)

private theorem localized_length {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (h : Function.Surjective (algebraMap R A)) (q : PrimeSpectrum A) :
    let p := PrimeSpectrum.comap (algebraMap R A) q
    FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal) (ModuleCat.of R A) =
      Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) := by
  let g := algebraMap R A
  let p := PrimeSpectrum.comap g q
  let L := Localization.AtPrime p.asIdeal
  let B := Localization.AtPrime q.asIdeal
  have hmon : p.asIdeal.primeCompl.map g = q.asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective g h q.asIdeal
  let f : L →+* B := IsLocalization.map B g (hmon.symm ▸ p.asIdeal.primeCompl.le_comap_map)
  let : IsLocalization (p.asIdeal.primeCompl.map g) B := hmon.symm ▸ inferInstanceAs
    (IsLocalization q.asIdeal.primeCompl B)
  have hf : Function.Surjective f :=
    IsLocalization.map_surjective_of_surjective p.asIdeal.primeCompl L B h
  have hk : RingHom.ker f = (RingHom.ker g).map (algebraMap R L) :=
    surjectiveLocalization_kernel p.asIdeal q.asIdeal g h rfl f (IsLocalization.map_comp _)
  let J := (RingHom.ker g).map (algebraMap R L)
  let e : (L ⧸ J) ≃+* B :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  change FiltrationBaseLength.length R L (ModuleCat.of R A) = Module.length B B
  exact (SurjectiveQuotientBaseChange.equiv R A L h).length_eq.trans
    ((Module.length_eq_of_surjective (M := L ⧸ J)
      (show Function.Surjective (algebraMap L (L ⧸ J)) from Ideal.Quotient.mk_surjective)).trans
      (length_self_ringEquiv e))

theorem length {Y Z : Scheme} (j : Y ⟶ Z) [IsClosedImmersion j] (y : Y)
    (p : PrimeSpectrum (Z.presheaf.stalk (j y))) (hp : RingHom.ker (j.stalkMap y).hom ≤ p.asIdeal) :
    let R := Z.presheaf.stalk (j y)
    let A := Y.presheaf.stalk y
    let : Algebra R A := (j.stalkMap y).hom.toAlgebra
    let q := Closed.StalkPrime.prime j y p hp
    let B := Y.presheaf.stalk (Y.fromSpecStalk y q)
    FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal) (ModuleCat.of R A) =
      Module.length B B := by
  let R := Z.presheaf.stalk (j y)
  let A := Y.presheaf.stalk y
  let : Algebra R A := (j.stalkMap y).hom.toAlgebra
  let q := Closed.StalkPrime.prime j y p hp
  let B := Y.presheaf.stalk (Y.fromSpecStalk y q)
  let : IsIso ((Y.fromSpecStalk y).stalkMap q) := Stalk.Localization.stalkMap_isIso Y y q
  let e : (Localization.AtPrime q.asIdeal) ≃+* B :=
    (StructureSheaf.stalkIso A q).toRingEquiv.trans
      (asIso ((Y.fromSpecStalk y).stalkMap q)).commRingCatIsoToRingEquiv.symm
  have h := localized_length (j.stalkMap_surjective y) q
  change FiltrationBaseLength.length R
    (Localization.AtPrime (PrimeSpectrum.comap (j.stalkMap y).hom q).asIdeal)
    (ModuleCat.of R A) = _ at h
  rw [Closed.StalkPrime.comap j y p hp] at h
  exact h.trans (length_self_ringEquiv e)

#print axioms length

end
end MumfordUpstream.ClosedStalkComponentLength

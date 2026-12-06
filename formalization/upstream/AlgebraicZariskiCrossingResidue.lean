import MumfordUpstream.AlgebraicAffineCrossingDescent
import Mumford.CubicPrincipalCrossingNeighbourhood

/-! A pointed étale crossing gives an actual residue sequence on a
principal Zariski open of the base. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.Etale A B] [Module.Flat A B]
  [Fintype ι] [Fintype κ] [LinearOrder ι]

/-- Around the image of a point on an affine étale crossing chart, a
principal Zariski neighbourhood carries a literal residue short exact
sequence for the two original divisor equations. -/
theorem exists_zariskiResidue_of_etaleCrossing (b : Basis ι A Ω[A⁄ℂ])
    (c : AffineCrossingData B κ) (g t : A) (hG : c.g = algebraMap A B g)
    (hT : c.t = algebraMap A B t) (q : PrimeSpectrum B) :
    ∃ a : A, PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
      ∃ z : AffineCrossingData (Localization.Away a) ι,
        z.g = algebraMap A (Localization.Away a) g ∧ z.t = algebraMap A (Localization.Away a) t ∧
        ∀ n, (z.logResidueShortComplex n).ShortExact := by
  have hD : D ℂ B (algebraMap A B g) = c.frame c.normalIndex := hG ▸ c.normalDerivative
  obtain ⟨a,i,ha,hCover,e,he,_⟩ := exists_principal_neighbourhood_with_normalFrame b c.frame c.normalIndex g hD q
  let C := Localization.Away a
  let T := Localization.Away (algebraMap A B a)
  let l := IsLocalization.Away.map C T (algebraMap A B) a
  let : Algebra C T := l.toAlgebra
  have hAC (r : A) : l (algebraMap A C r) = algebraMap B T (algebraMap A B r) :=
    IsLocalization.map_eq _ r
  let : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq (fun r =>
    (IsScalarTower.algebraMap_apply A B T r).trans (hAC r).symm)
  let : IsScalarTower ℂ C T := IsScalarTower.of_algebraMap_eq (fun r => by
    conv_rhs => rw [IsScalarTower.algebraMap_apply ℂ A C]
    change algebraMap ℂ T r = l (algebraMap A C (algebraMap ℂ A r))
    rw [hAC, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  let : Algebra.Etale B T := Algebra.Etale.of_isLocalizationAway (algebraMap A B a)
  let : Algebra.Etale C T := principalLocalization_etale (B := B) (T := T) (C := C) a
  let : Module.FaithfullyFlat C T := principalLocalization_faithful_of_flatImage
    (T := T) (C := C) a hCover
  let c' := etaleBaseChange (B := T) c
  have hg' : c'.g = algebraMap C T (algebraMap A C g) := by
    change algebraMap B T c.g = l (algebraMap A C g)
    rw [hG, hAC]
  have ht' : c'.t = algebraMap C T (algebraMap A C t) := by
    change algebraMap B T c.t = l (algebraMap A C t)
    rw [hT, hAC]
  let z := ofFaithfullyFlatEtale e i (algebraMap A C g) (algebraMap A C t) he c' hg' ht'
  exact ⟨a,ha,z,rfl,rfl,z.logResidueShortComplex_shortExact⟩

#print axioms exists_zariskiResidue_of_etaleCrossing

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

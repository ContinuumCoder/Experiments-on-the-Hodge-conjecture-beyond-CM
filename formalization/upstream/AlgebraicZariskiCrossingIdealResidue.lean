import MumfordUpstream.AlgebraicZariskiCrossingResidue
import MumfordUpstream.AlgebraicAffineCrossingBoundaryUnit
import MumfordUpstream.AlgebraicAffineCrossingStrictUnitAtPoint

/-! The pointed étale-to-Zariski residue construction only depends on the
two divisor ideals. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.Etale A B] [Module.Flat A B]
  [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]

/-- The pulled-back divisor ideals suffice for a pointed residue chart
on the base. Its equations are the actual restrictions of `g` and `t`. -/
theorem exists_zariskiResidue_of_etaleCrossingIdeals (b : Basis ι A Ω[A⁄ℂ])
    (c : AffineCrossingData B κ) (g t : A)
    (hG : Ideal.span ({c.g} : Set B) = Ideal.span {algebraMap A B g})
    (hT : Ideal.span ({c.t} : Set B) = Ideal.span {algebraMap A B t})
    (q : PrimeSpectrum B) (hq : c.g ∈ q.asIdeal) :
    ∃ a : A, PrimeSpectrum.comap (algebraMap A B) q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
      ∃ z : AffineCrossingData (Localization.Away a) ι,
        z.g = algebraMap A (Localization.Away a) g ∧ z.t = algebraMap A (Localization.Away a) t ∧
        ∀ n, (z.logResidueShortComplex n).ShortExact := by
  obtain ⟨v,hv⟩ := exists_unit_of_regular_principal_eq c.t (algebraMap A B t) c.boundaryRegular hT
  obtain ⟨u,hu⟩ := exists_unit_of_regular_principal_eq c.g (algebraMap A B g) c.normalRegular hG
  let c₀ := c.changeBoundaryUnit v
  have hc₀ : c₀.t = algebraMap A B t := hv.symm
  let p := c₀.frame.coord c₀.normalIndex (D ℂ B ((u : B)*c₀.g))
  let T := Localization.Away p
  obtain ⟨hp,d,hdg,hdt,_⟩ := c₀.exists_changeStrictUnit_atPoint u q hq
  have hq' : q ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum B)) := hp
  rw [← PrimeSpectrum.localization_away_comap_range T p] at hq'
  obtain ⟨r,hr⟩ := hq'
  let : Algebra.Etale B T := Algebra.Etale.of_isLocalizationAway p
  let : Algebra.Etale A T := Algebra.Etale.comp A B T
  let : Module.Flat A T := Module.Flat.trans A B T
  have hdG : d.g = algebraMap A T g := by
    rw [IsScalarTower.algebraMap_apply A B T,hu]
    exact hdg
  have hdT : d.t = algebraMap A T t := by
    rw [IsScalarTower.algebraMap_apply A B T,← hc₀]
    exact hdt
  obtain ⟨a,ha,z,hzG,hzT,hz⟩ := exists_zariskiResidue_of_etaleCrossing b d g t hdG hdT r
  rw [IsScalarTower.algebraMap_eq A B T,PrimeSpectrum.comap_comp_apply,hr] at ha
  exact ⟨a,ha,z,hzG,hzT,hz⟩

#print axioms exists_zariskiResidue_of_etaleCrossingIdeals

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

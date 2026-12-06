import MumfordUpstream.AlgebraicAffineCrossingStrictUnit
import MumfordUpstream.AlgebraicAffineCrossingDescent
import Mumford.CubicHypersurfaceZariskiFrame

/-! Changing the generator of the strict divisor needs an adapted
normal frame only on an open neighbourhood of the marked point. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι]
variable (c : AffineCrossingData A ι) (u : Aˣ)

/-- The normal coordinate of the new strict generator is a unit at every
point of the strict divisor. -/
theorem newStrictPivot_notMem (q : PrimeSpectrum A) (hq : c.g ∈ q.asIdeal) :
    c.frame.coord c.normalIndex (D ℂ A ((u : A)*c.g)) ∉ q.asIdeal := by
  let l := c.frame.coord c.normalIndex
  have hn : l (D ℂ A c.g) = 1 := by rw [c.normalDerivative]; simp [l, Basis.coord_apply]
  have hPivot : l (D ℂ A ((u : A) * c.g)) = (u : A) + c.g * l (D ℂ A (u : A)) := by
    rw [Derivation.leibniz, map_add, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul, mul_one]
  change l (D ℂ A ((u : A)*c.g)) ∉ q.asIdeal
  rw [hPivot]
  intro h
  have hu : (u : A) ∈ q.asIdeal := by
    simpa only [add_sub_cancel_right] using
      q.asIdeal.sub_mem h (q.asIdeal.mul_mem_right (l (D ℂ A (u : A))) hq)
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu u.isUnit)

/-- On the pointed principal neighbourhood, the new strict generator and
the original boundary equation carry the affine residue sequence. -/
theorem exists_changeStrictUnit_atPoint [LinearOrder ι] (q : PrimeSpectrum A) (hq : c.g ∈ q.asIdeal) :
    let p := c.frame.coord c.normalIndex (D ℂ A ((u : A)*c.g))
    let T := Localization.Away p
    p ∉ q.asIdeal ∧ ∃ d : AffineCrossingData T ι,
      d.g = algebraMap A T ((u : A)*c.g) ∧ d.t = algebraMap A T c.t ∧
      ∀ n, (d.logResidueShortComplex n).ShortExact := by
  let p := c.frame.coord c.normalIndex (D ℂ A ((u : A)*c.g))
  let T := Localization.Away p
  let : Algebra.Etale A T := Algebra.Etale.of_isLocalizationAway p
  let c' := c.etaleBaseChange (B := T)
  let v : Tˣ := Units.map (algebraMap A T).toMonoidHom u
  obtain ⟨b,hb,_⟩ := exists_localizedHypersurfaceFrame c.frame c.normalIndex ((u : A)*c.g)
  have hD : D ℂ T ((v : T)*c'.g) = b c.normalIndex := by
    change D ℂ T (algebraMap A T (u : A) * algebraMap A T c.g) = _
    rw [← map_mul]
    exact hb
  let d := c'.changeStrictUnit v b c.normalIndex hD
  refine ⟨c.newStrictPivot_notMem u q hq, d, ?_, rfl, d.logResidueShortComplex_shortExact⟩
  exact (map_mul (algebraMap A T) (u : A) c.g).symm

#print axioms newStrictPivot_notMem
#print axioms exists_changeStrictUnit_atPoint

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

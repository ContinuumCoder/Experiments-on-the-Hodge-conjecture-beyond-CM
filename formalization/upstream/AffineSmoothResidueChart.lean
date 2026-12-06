import MumfordUpstream.AlgebraicAffineResidueOffBoundary
import Mumford.CubicHypersurfaceZariskiFrame
import Mumford.SmoothHypersurfaceNormalPivot

/-! A pure smooth hypersurface has a residue chart without any additional
boundary equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem exists_withoutBoundary_at_smoothPoint {A ι : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FormallySmooth ℂ A] [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (g : A) (hg : IsRegular g) [Algebra.FormallySmooth ℂ (hypersurfaceRing g)]
    (q : PrimeSpectrum A) (hq : g ∈ q.asIdeal) :
    ∃ a : A, a ∉ q.asIdeal ∧ ∃ z : AffineCrossingData (Localization.Away a) ι,
      z.g = algebraMap A (Localization.Away a) g ∧ z.t = 1 ∧ ∀ n, (z.logResidueShortComplex n).ShortExact := by
  obtain ⟨i,hi⟩ := exists_normalPivot_of_smoothQuotient b g hg q hq
  let a := b.coord i (D ℂ A g)
  let T := Localization.Away a
  obtain ⟨e,hD,_⟩ := exists_localizedHypersurfaceFrame b i g
  let : Module.Flat A T := IsLocalization.flat T (.powers a)
  let z := withoutBoundary e i (algebraMap A T g) hD (Mumford.isRegular_algebraMap_of_flat hg)
  exact ⟨a,hi,z,rfl,rfl,z.logResidueShortComplex_shortExact⟩

#print axioms exists_withoutBoundary_at_smoothPoint

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

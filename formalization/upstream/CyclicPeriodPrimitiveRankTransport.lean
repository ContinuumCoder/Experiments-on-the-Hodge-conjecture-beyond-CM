import MumfordUpstream.CubicPrimitivePeriodChart
import MumfordUpstream.CyclicPeriodIntervalNormTransport

/-! The exact six-dimensional primitive space exists at every distinct
branch configuration. The certified period construction supplies one basis
and deck-equivariant topological transport supplies the rank everywhere. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CubicAmbientTopology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem compactPrimitiveDeck_finrank_six_all (b : CoverType)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ b.coverDegree) :
    finrank (PrimitiveDeckField b) (compactPeriodRationalPrimitiveProjector b p hp ζ hζ.pow_eq_one).range = 6 := by
  let hz := hζ.pow_eq_one
  obtain ⟨a,l,x,hq,_,_,_,_,e,_,_⟩ := exists_certified_reference_primitivePeriodCoordinates b ζ hz hζ
  let q := (fixedBranchSlice a l x).points
  have hInv : finrank ℂ (compactPeriodDeckEigenspace b q hq ζ hz ζ⁻¹) = 6 :=
    e.finrank_eq.trans (by simp [Module.finrank_pi])
  have hs : star ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one b.coverDegree_ne_zero)).symm
  have hInvStar : star ζ⁻¹ = ζ := by rw [← hs,star_star]
  have hDir : finrank ℂ (compactPeriodDeckEigenspace b q hq ζ hz ζ) = 6 := by
    rw [← hInv]
    rw [compactPeriod_deck_eigen_finrank, compactPeriod_deck_eigen_finrank, hs, hInvStar, add_comm]
  obtain ⟨E,hE⟩ := exists_compactPeriod_deckMarking b p q hp hq
  obtain ⟨L,_,_,_,hL,_,_⟩ := compactPrimitiveHermitian_scale_of_marking b hp hq ζ hz E (hE ζ hz)
  let L₀ : (compactPeriodRationalPrimitiveProjector b q hq ζ hz).range ≃ₗ[PrimitiveDeckField b]
      (compactPeriodRationalPrimitiveProjector b p hp ζ hz).range :=
    { toEquiv := L.toEquiv
      map_add' := L.map_add
      map_smul' := fun a x => (hL a x).symm }
  exact L₀.finrank_eq.symm.trans (compactPrimitiveDeck_finrank_six b q hq ζ hz hζ hDir hInv)

#print axioms compactPrimitiveDeck_finrank_six_all

end

end MumfordUpstream.CyclicPeriodCompactCurve

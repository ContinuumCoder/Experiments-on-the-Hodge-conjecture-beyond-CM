import MumfordUpstream.HolomorphicDimensionVanishing
import MumfordUpstream.AdditiveHolomorphicBettiReadout

/-! In top degree the mapped holomorphic de Rham cochain is closed
because the following actual holomorphic coefficient sheaf vanishes. -/

namespace MumfordUpstream.HolomorphicTopDegreeSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E : Type) (T : TopCat.{0}) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ∞ T]

private abbrev C := ModuleCat.{0} ℂ
private abbrev P := presheafToSheaf (Opens.grothendieckTopology T) C

theorem holomorphicSheafComplex_term_isZero {n : ℕ} (hn : Module.finrank ℂ E < n) :
    IsZero ((Holomorphic.SheafComplex.sheafComplex E T).X n) := by
  have h : IsZero ((Holomorphic.Presheaf.presheafComplex E T).X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a = 0
    exact MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt hn a
  exact (P T).map_isZero h

theorem additiveHolomorphicPlus_term_isZero {n : ℕ} (hn : Module.finrank ℂ E < n) :
    IsZero ((additiveHolomorphicPlus T E).obj.X (n : ℤ)) := by
  let K := Holomorphic.SheafComplex.sheafComplex E T
  let i := ComplexShape.embeddingUpIntGE 0
  let a := K.extendXIso i (show i.f n = (n : ℤ) by simp [i])
  exact (complexSheafUnderlying T).map_isZero ((holomorphicSheafComplex_term_isZero E T hn).of_iso a)

#print axioms additiveHolomorphicPlus_term_isZero

end
end MumfordUpstream.HolomorphicTopDegreeSheaf

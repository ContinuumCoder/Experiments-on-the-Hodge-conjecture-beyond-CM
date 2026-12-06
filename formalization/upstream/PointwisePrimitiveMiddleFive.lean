import MumfordUpstream.PrimitiveMiddleFiveSigned
import MumfordUpstream.PrimitiveNeutralIncidence

/-! The common phase of the five-dimensional primitive Kähler wedge. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4900
set_option maxHeartbeats 2100000

theorem primitive_middle_five_signed_blocks {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin 5) ℂ E) (a ac : FormValue E 5) (χ : ℂ)
    (hprim : covectorWedge (coframeKahlerForm b.toBasis) a = 0)
    (hrot : ∀ v : Fin 5 → E, a (fun i => Complex.I • v i) = χ * a v)
    (hconj : ∀ v, ac v = star (a v)) :
    ∀ σ : Equiv.Perm (Fin 10),
      σ.sign • ac (fun i => pairedRealBasis b.toBasis (σ (Fin.natAdd 5 i))) =
        star χ * star (a (fun i => pairedRealBasis b.toBasis (σ (Fin.castAdd 5 i)))) :=
  primitive_middle_five_signed_blocks_of_complement b.toBasis a ac χ
    (fun s hs => primitive_middle_rotated_complement (pairedRealBasis b.toBasis) a s hs
      (coframeKahlerWedge_incidence b a hprim)) hrot hconj

#print axioms primitive_middle_five_signed_blocks

end
end Mumford.Betti

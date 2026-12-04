import MumfordUpstream.CubicNewtonAnalyticGerm

/-! The genuine local inverse of the quadratic Newton correction
induces an inverse on the holomorphic local rings. -/

namespace MumfordUpstream.CubicAnalyticJets

open Set Filter
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem correctionGermPullback_bijective (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    Function.Bijective (correctionGermPullback D hD) := by
  obtain ⟨U, h₀, h₁, hF, hA⟩ := correctionFive_localEquiv D hD
  have hU₀ : U 0 = 0 := congrFun hF 0 |>.trans (correctionFive_zero D hD)
  have hI₀ : U.symm 0 = 0 :=
    (congrArg U.symm hU₀.symm).trans (U.left_inv h₀)
  have hT : Tendsto U.symm (𝓝 (0 : Coordinates 5)) (𝓝 0) := by
    simpa only [hI₀] using hA.continuousAt.tendsto
  have hComp (a : OriginGerm 5) (g : Coordinates 5 → ℂ)
      (hg : (g : Germ (𝓝 (0 : Coordinates 5)) ℂ) = a.val) :
      (correctionGermPullback D hD a).val =
        ((g ∘ correctionFive D) : Germ (𝓝 (0 : Coordinates 5)) ℂ) := by
    rw [correctionGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicPullbackAt_val, ← hg]
    rfl
  constructor
  · intro a b h
    obtain ⟨f, hf, _⟩ := a.property
    obtain ⟨g, hg, _⟩ := b.property
    have he : f ∘ correctionFive D =ᶠ[𝓝 (0 : Coordinates 5)] g ∘ correctionFive D :=
      Germ.coe_eq.mp ((hComp a f hf).symm.trans
        ((congrArg Subtype.val h).trans (hComp b g hg)))
    apply Subtype.ext
    rw [← hf, ← hg]
    apply Germ.coe_eq.mpr
    filter_upwards [hT.eventually he, U.open_target.mem_nhds h₁] with x hx hUx
    have hu : correctionFive D (U.symm x) = x :=
      (congrFun hF (U.symm x)).symm.trans (U.right_inv hUx)
    simpa only [Function.comp_apply, hu] using hx
  · intro b
    obtain ⟨g, hg, V, hV, hV₀, hdiff⟩ := b.property
    have hgerm := hA.eventually_analyticAt.and (hT.eventually (hV.mem_nhds hV₀))
    obtain ⟨W, hSub, hW, hW₀⟩ := mem_nhds_iff.mp hgerm
    have hd : DifferentiableOn ℂ (g ∘ U.symm) W := by
      apply hdiff.comp
      · intro x hx
        exact (hSub hx).1.differentiableAt.differentiableWithinAt
      · intro x hx
        exact (hSub hx).2
    let a := ofFunction (0 : Coordinates 5) (g ∘ U.symm) hW hW₀ hd
    refine ⟨a, Subtype.ext ?_⟩
    rw [hComp a (g ∘ U.symm) rfl, ← hg]
    apply Germ.coe_eq.mpr
    filter_upwards [U.open_source.mem_nhds h₀] with x hx
    have hu : U.symm (correctionFive D x) = x := by
      rw [← congrFun hF x]
      exact U.left_inv hx
    simp only [Function.comp_apply, hu]

/-- The analytic local coordinate substitution is a ring equivalence
on exactly the germs used in the first Hodge ideal calculation. -/
def correctionGermRingEquiv (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) : OriginGerm 5 ≃+* OriginGerm 5 :=
  RingEquiv.ofBijective (correctionGermPullback D hD) (correctionGermPullback_bijective D hD)

#print axioms correctionGermPullback_bijective

end
end MumfordUpstream.CubicAnalyticJets

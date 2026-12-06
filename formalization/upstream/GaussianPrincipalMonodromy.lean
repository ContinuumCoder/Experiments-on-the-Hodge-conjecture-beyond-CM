import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mumford.ComplexOpenAvoidFinite
import MumfordUpstream.GaussianPrincipalProductChartRestriction

/-! Removing further roots of a polynomial on the original Gauss
parameter line gives the expected map on fundamental groups. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Set TopologicalSpace Polynomial
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianAuxiliaryCurves (nativeFiniteParameterPoint_injective)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := gaussianPrincipalAnalyticParameter g
private def planeOpen (g : ℂ[X]) : Opens (TopCat.of ℂ) :=
  ⟨{z | g.eval z ≠ 0}, isOpen_ne_fun g.continuous continuous_const⟩

private def coordinate (g : ℂ[X]) : S g ≃ₜ planeOpen g := by
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver g)
  exact h.isEmbedding.toHomeomorph.symm.trans (gaussianPrincipalParameterHomeomorph g)

private theorem coordinate_over (g : ℂ[X]) (x : S g) :
    finiteParameterPoint (coordinate g x).val = x.val := by
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver g)
  let F := h.isEmbedding.toHomeomorph
  exact (gaussianPrincipalParameterHomeomorph_over g (F.symm x)).symm.trans
    (congrArg Subtype.val (F.apply_symm_apply x))

def gaussianAnalyticParameterInclusion {d g : ℂ[X]} (h : d ∣ g) : C(S g,S d) :=
  ⟨fun x => ⟨x.val,gaussianPrincipalAnalyticParameter_le_of_dvd h x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Detouring around a finite set in an open complex plane gives a
surjection on based fundamental groups. The formulation transports
the inclusion along any pair of commuting homeomorphisms. -/
def FundamentalGroupSurjectionAfterFiniteRemoval : Prop :=
  ∀ {U V : TopCat.{0}} (j : C(V,U)) (u v : Opens (TopCat.of ℂ)), v ≤ u →
    (SDiff.sdiff (u : Set ℂ) (v : Set ℂ)).Finite →
    (a : U ≃ₜ u) → (b : V ≃ₜ v) →
    (∀ x, (a (j x)).val = (b x).val) →
    ∀ x, Function.Surjective (FundamentalGroup.map j x)

theorem fundamentalGroupSurjectionAfterFiniteRemoval : FundamentalGroupSurjectionAfterFiniteRemoval := by
  intro U V j u v huv hFin a b h x
  exact Mumford.ComplexOpenAvoidFinite.fundamentalGroup_map_surjective u.isOpen huv hFin a b j h x

theorem gaussianAnalyticParameter_fundamentalGroup_surjective
    (remove : FundamentalGroupSurjectionAfterFiniteRemoval) {d g : ℂ[X]}
    (hg : g ≠ 0) (h : d ∣ g) (x : S g) :
    Function.Surjective (FundamentalGroup.map (gaussianAnalyticParameterInclusion h) x) := by
  have hLe : planeOpen g ≤ planeOpen d := by
    obtain ⟨e,rfl⟩ := h
    intro z hz
    change (d * e).eval z ≠ 0 at hz
    rw [eval_mul,mul_ne_zero_iff] at hz
    exact hz.1
  have hFin : (SDiff.sdiff (planeOpen d : Set ℂ) (planeOpen g : Set ℂ)).Finite := by
    apply (finite_gaussianPrincipalParameterExcluded g hg).subset
    intro z hz
    exact not_not.mp hz.2
  apply remove (U := TopCat.of (S d)) (V := TopCat.of (S g))
    (gaussianAnalyticParameterInclusion h) (planeOpen d) (planeOpen g) hLe hFin
    (coordinate d) (coordinate g) _ x
  intro y
  apply nativeFiniteParameterPoint_injective
  exact (coordinate_over d (gaussianAnalyticParameterInclusion h y)).trans (coordinate_over g y).symm

#print axioms fundamentalGroupSurjectionAfterFiniteRemoval
#print axioms gaussianAnalyticParameter_fundamentalGroup_surjective

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

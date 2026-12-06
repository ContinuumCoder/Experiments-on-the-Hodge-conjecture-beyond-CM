import MumfordUpstream.NormalChartOpenBettiGerm
import MumfordUpstream.LogarithmicMeridianThom

/-! A map given by the normal coordinate detects the meridian on every
smaller neighborhood of the center of a smooth divisor chart. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory TopologicalSpace
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev C := ModuleCat.of ℂ ℂ

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)
  (U : Opens (TopCat.of N)) (hU : (U : Set N) = (Set.range f)ᶜ)
  {S : TopCat.{0}} (j : S ⟶ TopCat.of N) (e : S ≅ TopCat.of U)
  (hj : j = e.hom ≫ U.inclusion')

private abbrev pre (V : Opens (TopCat.of N)) := (Opens.map j).obj V

def normalChartToOpenPreimage (V : Opens (TopCat.of N)) (hV : P.neighborhood ⊆ V) :
    TopCat.of P.relativeComplement ⟶ TopCat.of (pre j V) :=
  TopCat.ofHom (by
    let g (z : P.relativeComplement) : U := ⟨z.val.val, by
      change z.val.val ∈ (U : Set N)
      rw [hU]
      exact z.property⟩
    let a : P.relativeComplement → S := fun z => e.inv (g z)
    have ha : Continuous a := e.inv.hom.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hb (z : P.relativeComplement) : j (a z) ∈ V := by
      rw [hj]
      change ((e.hom (e.inv (g z))) : N) ∈ V
      rw [show e.hom (e.inv (g z)) = g z from ConcreteCategory.congr_hom e.inv_hom_id (g z)]
      exact hV z.val.property
    exact ⟨fun z => ⟨a z,hb z⟩,ha.subtype_mk hb⟩)

theorem normalChartToOpenPreimage_ambient (V : Opens (TopCat.of N))
    (hV : P.neighborhood ⊆ V) (z : P.relativeComplement) :
    j ((normalChartToOpenPreimage P U hU j e hj V hV) z).val = z.val.val := by
  let v : U := ⟨z.val.val,by change z.val.val ∈ (U : Set N); rw [hU]; exact z.property⟩
  change j (e.inv v) = z.val.val
  rw [hj]
  change ((e.hom (e.inv v)) : N) = z.val.val
  exact congrArg Subtype.val (ConcreteCategory.congr_hom e.inv_hom_id v)

private abbrev normal := subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo

/-- Pullback of the ordinary meridian to the punctured neighborhood is
nonzero when the defining map is the transverse coordinate there. -/
theorem normalChartMeridian_pullback_ne_zero
    (V : Opens (TopCat.of N)) (hV : P.neighborhood ⊆ V)
    (q : TopCat.of (pre j V) ⟶ TopCat.of puncturedPlane)
    (hq : ∀ z : P.relativeComplement,
      q ((normalChartToOpenPreimage P U hU j e hj V hV) z) = normal P z) :
    Functor.singularCohomologyPullback C q 1 normalizedMeridianBettiClass ≠ 0 := by
  let a := normalChartToOpenPreimage P U hU j e hj V hV
  have h : a ≫ q = normal P := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext hq
  intro hz
  have h₀ := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp C a q 1)
    normalizedMeridianBettiClass
  rw [h,ConcreteCategory.comp_apply,hz,map_zero,← normalChartComplexComplementIso_hom P 1 (by decide)] at h₀
  have hn : normalizedMeridianBettiClass ≠ 0 := by
    intro hn
    apply (show (1 : ℂ) ≠ 0 from one_ne_zero)
    apply normalizedMeridianBettiIso.injective
    rw [normalizedMeridianBettiIso_apply,one_smul,hn,map_zero]
  apply hn
  let b := (normalChartComplexComplementIso P 1 (by decide)).hom
  exact (ConcreteCategory.bijective_of_isIso b).1 (h₀.trans b.hom.map_zero.symm)

#print axioms normalChartMeridian_pullback_ne_zero

end
end MumfordUpstream.ComplexNormalChartCohomology

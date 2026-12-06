import MumfordUpstream.PointedHilbertMultisection
import MumfordUpstream.CurveFiberHilbertParameter

/-! At a common very general parameter the finite multisections of all
specified Hilbert families can keep the original classifying point. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.GenericMultisection
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev A := Spec (.of ℂ[X])

theorem exists_complexFiber_pointedHilbertMultisection
    {X : Over A} (B : Has.Core.ProjectivePresentation X) (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ z : ℂ, g.eval z ≠ 0 ∧ ∀ F : Hilbert.Functor.Family X (Over.mk (evalPoint z)),
      ∃ (P : Polynomial ℚ) (a : Over.mk (evalPoint z) ⟶ (projectiveHilbertFamily B P).parameter)
        (D : (projectiveHilbertFamily B P).Components),
        let H := projectiveHilbertFamily B P
        a.left (⊥ : PrimeSpectrum ℂ) ∈ D.val ∧
          Hilbert.Functor.pullbackFamily X a H.universal = F ∧
          ∃ (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport D))) (U : A.Opens),
            let p := reducedSupportι R ≫ H.componentMap D
            genericPoint A ∈ U ∧ IsFinite (p ∣_ U) ∧ Etale (p ∣_ U) ∧
              Function.Surjective (p ∣_ U) ∧ IsFinite p ∧
              ∃ s : Spec (.of ℂ) ⟶ reducedSupportScheme R,
                s ≫ reducedSupportι R ≫ reducedSupportι (H.componentSupport D) = a.left := by
  obtain ⟨z, hz, hDom⟩ := exists_only_dominating_projectiveHilbertComponents B g hg
  refine ⟨z, hz, fun F => ?_⟩
  obtain ⟨P, a, ha⟩ := exists_complexFiber_hilbertClassifyingMorphism B (evalPoint z) F
  let H := projectiveHilbertFamily B P
  let x := a.left (⊥ : PrimeSpectrum ℂ)
  have hx : x ∈ ⋃₀ irreducibleComponents H.parameter.left := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
  let D : H.Components := ⟨Z, hZ⟩
  have hRange : x ∈ Set.range (reducedSupportι (H.componentSupport D)) := by
    rw [range_reducedSupportι]
    exact hxZ
  obtain ⟨u, hu⟩ := hRange
  have hLine : H.parameter.hom x = complexParameter z := by
    have h := congrArg (fun f : Spec (.of ℂ) ⟶ A => f (⊥ : PrimeSpectrum ℂ)) a.w
    exact h
  have hd : genericPoint A ∈ Set.range (H.componentMap D) :=
    hDom P D ⟨u, (congrArg H.parameter.hom hu).trans hLine⟩
  exact ⟨P, a, D, hxZ, ha, exists_pointed_finiteEtale_Hilbert_multisection H D hd z a hxZ⟩

#print axioms exists_complexFiber_pointedHilbertMultisection

end
end MumfordUpstream.CurveProjectiveHilbertFamilies

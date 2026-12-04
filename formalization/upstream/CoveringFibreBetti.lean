import MumfordUpstream.FiberBettiStalk
import Mathlib.Topology.Covering.Basic

/-! On an evenly covered neighborhood the actual fibre has a continuous
retraction. Thus every fibre class is represented by an ordinary germ. -/

namespace MumfordUpstream.CoveringFibreBetti

open CategoryTheory TopologicalSpace TopCat.Presheaf
open Mumford.FiberBettiStalk
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ

variable {E S : TopCat.{0}} (g : E ⟶ S) (s : S) (h : IsCoveringMap g)

include h in
theorem covering_fibre_discreteTopology : DiscreteTopology (fiberSpace g s) :=
  (h s).discreteTopology_fiber

include h in
/-- Ordinary cohomology on the finite covering curve has a germ with
any prescribed cohomology class on the actual fibre. -/
theorem stalkToFiberBetti_surjective_of_covering (n : ℕ) :
    Function.Surjective (stalkToFiberBetti g s n) := by
  obtain ⟨_,V,hs,hV,_,u,hu⟩ := h s
  let U : Opens S := ⟨V,hV⟩
  let a := fiberToOpen g s U hs
  let t : V := ⟨s,hs⟩
  let r₀ : ((Opens.map g).obj U) → E := fun x => u.symm (t,(u x).2)
  have hr₀ : Continuous r₀ := continuous_subtype_val.comp
    (u.symm.continuous.comp (continuous_const.prodMk (continuous_snd.comp u.continuous)))
  have hPar (x) : g (r₀ x) = s := by
    change g (u.symm (t,(u x).2)) = s
    rw [← hu (u.symm (t,(u x).2)),u.apply_symm_apply]
  let r : _ ⟶ fiberSpace g s := TopCat.ofHom ⟨fun x => ⟨r₀ x,hPar x⟩,hr₀.subtype_mk _⟩
  have hRet : a ≫ r = 𝟙 _ := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    change (u.symm (t,(u (a x)).2)).val = x.val
    have h₁ : t = (u (a x)).1 := by
      apply Subtype.ext
      exact (hu (a x)).trans x.property |>.symm
    rw [h₁,Prod.eta,u.symm_apply_apply]
    rfl
  intro v
  let v₀ := Functor.singularCohomologyPullback Q r n v
  refine ⟨(fiberBettiPresheaf g n).germ U s hs v₀,?_⟩
  have h₀ := ConcreteCategory.congr_hom (germ_stalkToFiberBetti g s n U hs) v₀
  have h₁ := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q a r n) v
  change _ = Functor.singularCohomologyPullback Q a n v₀ at h₀
  change Functor.singularCohomologyPullback Q (a ≫ r) n v = Functor.singularCohomologyPullback Q a n v₀ at h₁
  rw [hRet,Functor.singularCohomologyPullback_id] at h₁
  exact h₀.trans h₁.symm

#print axioms stalkToFiberBetti_surjective_of_covering

end
end MumfordUpstream.CoveringFibreBetti

import MumfordUpstream.StratifiedProductFiber
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy

/-! Total-space Betti classes have constant restriction in a stratified product. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory TopologicalSpace
open Mumford.FiberBettiStalk
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {s : S} {V : Opens S}
  (C : StratifiedProductChart f R s V)

private abbrev fibreIso (t : V) : TopCat.of (fiberSpace f s) ≅ TopCat.of (fiberSpace f t.val) :=
  TopCat.isoOfHomeo (C.fibreHomeomorph t.property)

private def fibreInclusion (t : S) : fiberSpace f t ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

private abbrev fibreInclude (t : V) : TopCat.of (fiberSpace f s) ⟶ X :=
  (fibreIso C t).hom ≫ fibreInclusion (f := f) t.val

/-- The restrictions of an actual total-space class agree in the common
fibre, in particular for the degree-two class of a relative embedding. -/
theorem fibre_pullbacks_total_class_eq {t₀ t₁ : V} (p : Path t₀ t₁) (n : ℕ)
    (a : Basic.singularCohomology Q X n) :
    Functor.singularCohomologyPullback Q (fibreIso C t₀).hom n
      (Functor.singularCohomologyPullback Q (fibreInclusion (f := f) t₀.val) n a) =
    Functor.singularCohomologyPullback Q (fibreIso C t₁).hom n
      (Functor.singularCohomologyPullback Q (fibreInclusion (f := f) t₁.val) n a) := by
  let H : TopCat.Homotopy (fibreInclude C t₀) (fibreInclude C t₁) :=
    ⟨⟨fun tx : unitInterval × fiberSpace f s => (C.homeomorph (p tx.1,tx.2)).val,
      continuous_subtype_val.comp (C.homeomorph.continuous.comp
        ((p.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
      fun x => by
        change (C.homeomorph (p 0,x)).val = (C.homeomorph (t₀,x)).val
        rw [p.source],
      fun x => by
        change (C.homeomorph (p 1,x)).val = (C.homeomorph (t₁,x)).val
        rw [p.target]⟩
  have h := Homotopy.singularCohomologyPullback_eq Q H n
  simp only [fibreInclude,Functor.singularCohomologyPullback_comp] at h
  exact ConcreteCategory.congr_hom h a

#print axioms fibre_pullbacks_total_class_eq

end
end MumfordUpstream.StratifiedProductFiber

import MumfordUpstream.ModuleSheafBasisGluing
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Short exactness of module sheaves can be checked on a basis where
the actual module maps are exact on sections. -/

namespace MumfordUpstream.ModuleSheafBasisGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Scheme.{0}} {ι : Type*} (W : ι → X.Opens) (hW : Opens.IsBasis (Set.range W))

include hW

private theorem epi_of_basisSurjective {M N : X.Modules} (g : M ⟶ N)
    (hs : ∀ j, Function.Surjective (g.val.app (op (W j)))) : Epi g := by
  constructor
  intro M' a b h
  apply hom_ext W hW N M'
  intro j x
  obtain ⟨v,rfl⟩ := hs j x
  exact congrArg (fun k => k.val.app (op (W j)) v) h

private theorem mono_of_basisInjective {M N : X.Modules} (f : M ⟶ N)
    (hs : ∀ j, Function.Injective (f.val.app (op (W j)))) : Mono f := by
  constructor
  intro M' a b h
  apply hom_ext W hW M' M
  intro j x
  apply hs j
  exact congrArg (fun k => k.val.app (op (W j)) x) h

/-- Exact sequences on a basis of affine opens give a short exact
sequence in the category of ambient module sheaves. -/
theorem shortExact_of_basisSections (S : ShortComplex X.Modules)
    (hi : ∀ j, Function.Injective (S.f.val.app (op (W j))))
    (he : ∀ j, Function.Exact (S.f.val.app (op (W j))) (S.g.val.app (op (W j))))
    (hs : ∀ j, Function.Surjective (S.g.val.app (op (W j)))) : S.ShortExact := by
  refine { exact := S.exact_iff_epi_kernel_lift.mpr ?_
           mono_f := mono_of_basisInjective W hW S.f hi
           epi_g := epi_of_basisSurjective W hW S.g hs }
  let l := kernel.lift S.g S.f S.zero
  apply epi_of_basisSurjective W hW l
  intro j v
  let U := op (W j)
  let k := kernel.ι S.g
  let C := SheafOfModules.evaluation X.ringCatSheaf U
  have hm : Mono (C.map k) := inferInstance
  have hinj : Function.Injective (k.val.app U) := (ModuleCat.mono_iff_injective (C.map k)).mp hm
  have hz : S.g.val.app U (k.val.app U v) = 0 :=
    congrArg (fun a => a.val.app U v) (kernel.condition S.g)
  obtain ⟨w,hw⟩ := (he j (k.val.app U v)).mp hz
  refine ⟨w,hinj ?_⟩
  exact (congrArg (fun a => a.val.app U w) (kernel.lift_ι S.g S.f S.zero)).trans hw

section Glued

variable (F G H : X.Modules)
  (f : ∀ j, F.val.obj (op (W j)) ⟶ G.val.obj (op (W j)))
  (g : ∀ j, G.val.obj (op (W j)) ⟶ H.val.obj (op (W j)))
  (hf : ∀ i j (h : W j ≤ W i) (x : F.val.obj (op (W i))),
    f j (F.val.map (homOfLE h).op x) = G.val.map (homOfLE h).op (f i x))
  (hg : ∀ i j (h : W j ≤ W i) (x : G.val.obj (op (W i))),
    g j (G.val.map (homOfLE h).op x) = H.val.map (homOfLE h).op (g i x))
  (he : ∀ j, Function.Exact (f j) (g j))

/-- Glue compatible exact section maps on a basis to a sequence of the
original module sheaves. -/
def gluedShortComplex : ShortComplex X.Modules :=
  ShortComplex.mk (glue W hW F G f hf) (glue W hW G H g hg) (by
    apply hom_ext W hW F H
    intro j x
    change (glue W hW G H g hg).val.app (op (W j))
      ((glue W hW F G f hf).val.app (op (W j)) x) = 0
    rw [glue_app, glue_app]
    exact (he j).apply_apply_eq_zero x)

theorem gluedShortComplex_shortExact (hi : ∀ j, Function.Injective (f j))
    (hs : ∀ j, Function.Surjective (g j)) : (gluedShortComplex W hW F G H f g hf hg he).ShortExact := by
  let S := gluedShortComplex W hW F G H f g hf hg he
  have hF (j : ι) : (S.f.val.app (op (W j)) : _ → _) = f j := funext (glue_app W hW F G f hf j)
  have hG (j : ι) : (S.g.val.app (op (W j)) : _ → _) = g j := funext (glue_app W hW G H g hg j)
  refine shortExact_of_basisSections W hW S ?_ ?_ ?_
  · intro j
    rw [hF]
    exact hi j
  · intro j
    rw [hF,hG]
    exact he j
  · intro j
    rw [hG]
    exact hs j

end Glued

#print axioms shortExact_of_basisSections
#print axioms gluedShortComplex_shortExact

end
end MumfordUpstream.ModuleSheafBasisGluing

import MumfordUpstream.OpenModuleMapTopSections

/-! A map into a module whose sections are determined on a fixed open is
determined by its composition with a morphism invertible on that open. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem moduleMap_eq_of_restrict_eq_of_denseSections {X : Scheme.{0}} {M N : X.Modules}
    (V : X.Opens)
    (hN : ∀ U : X.Opens, Function.Injective (N.val.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op))
    {f g : M ⟶ N}
    (h : (Scheme.Modules.restrictFunctor V.ι).map f = (Scheme.Modules.restrictFunctor V.ι).map g) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  let U₀ := U.unop
  let W := V ⊓ U₀
  let hW : W ≤ U₀ := inf_le_right
  let atOpen := (homOfLE hW).op
  let v : V.toScheme.Opens := V.ι ⁻¹ᵁ U₀
  have hv : V.ι ''ᵁ v = W := by
    rw [show v = V.ι ⁻¹ᵁ U₀ from rfl,Scheme.Hom.image_preimage_eq_opensRange_inf,V.opensRange_ι]
  have hh := congrArg (fun m : M.restrict V.ι ⟶ N.restrict V.ι => m.val.app (op v)) h
  have hf : ∀ t : Γ(M,V.ι ''ᵁ v),
      f.val.app (op (V.ι ''ᵁ v)) t = g.val.app (op (V.ι ''ᵁ v)) t := by
    intro t
    exact ConcreteCategory.congr_hom hh t
  rw [hv] at hf
  apply hN U₀
  exact ((PresheafOfModules.naturality_apply f.val atOpen s).symm.trans
    ((hf (M.val.map atOpen s)).trans
      (PresheafOfModules.naturality_apply g.val atOpen s)))

theorem moduleMap_eq_of_comp_eq_of_denseSections {X : Scheme.{0}} {K M N : X.Modules}
    (V : X.Opens)
    (hN : ∀ U : X.Opens, Function.Injective (N.val.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op))
    (a : K ⟶ M) (ha : IsIso ((Scheme.Modules.restrictFunctor V.ι).map a))
    {f g : M ⟶ N} (h : a ≫ f = a ≫ g) : f = g := by
  let R := Scheme.Modules.restrictFunctor V.ι
  let : IsIso (R.map a) := ha
  apply moduleMap_eq_of_restrict_eq_of_denseSections V hN
  exact (cancel_epi (R.map a)).mp (by simpa only [Functor.map_comp] using congrArg R.map h)

#print axioms moduleMap_eq_of_comp_eq_of_denseSections

end
end MumfordUpstream

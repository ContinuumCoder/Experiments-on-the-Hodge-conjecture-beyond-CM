import MumfordUpstream.InverseCartierTensorTranspose
import MumfordUpstream.IntegralModuleDenseRestriction
import MumfordUpstream.ModuleOpenRestrictionBasics
import MumfordUpstream.CartierPoleMapFromSquare
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorExact
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations

/-! An invertible module that maps injectively into the unit has
trivial self-braiding. Dense restriction tests the injectivity. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open IntegralModuleDenseRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance cartierSelfBraidingMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance cartierSelfBraidingSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private theorem invertible_finiteFrames {X : Scheme.{0}} {M : X.Modules}
    (hM : Invertible.Scheme.Modules.IsInvertible M) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ I : Type, Finite I ∧
      Nonempty (M.restrict V.ι ≅ SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) := by
  obtain ⟨J,U,hU,e⟩ := hM
  have hx : x ∈ ⨆ j, U j := hU.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨U j,hj,PUnit,inferInstance,⟨?_⟩⟩
  exact Invertible.Scheme.Modules.restrictIsoOfPullbackIso M (U j) (e j).some ≪≫
    (Finite.Presentations.freeSingletonUnitIso (U j).toScheme.ringCatSheaf).symm

theorem mono_of_invertible_restrict_isIso {X : Scheme.{0}} [IsReduced X] [IsLocallyNoetherian X]
    {M N : X.Modules} (hM : Invertible.Scheme.Modules.IsInvertible M) (D : X.Opens) (hD : Dense (D : Set X))
    (a : M ⟶ N) [IsIso ((Scheme.Modules.restrictFunctor D.ι).map a)] : Mono a := by
  constructor
  intro P f g h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let V := U.unop
  let d := (homOfLE (inf_le_right : D ⊓ V ≤ V)).op
  have h₁ : a.val.app (op V) (f.val.app (op V) s) = a.val.app (op V) (g.val.app (op V) s) :=
    ConcreteCategory.congr_hom (congrArg (fun k : P ⟶ N => k.val.app (op V)) h) s
  have h₂ := congrArg (N.val.map d) h₁
  apply module_restrict_injective M (invertible_finiteFrames hM) D hD V
  apply (moduleMap_app_bijective_of_restrict_isIso D a (D ⊓ V) inf_le_left).injective
  exact (PresheafOfModules.naturality_apply a.val d (f.val.app (op V) s)).trans
    (h₂.trans (PresheafOfModules.naturality_apply a.val d (g.val.app (op V) s)).symm)

theorem invertible_selfBraiding_of_mono_to_unit {X : Scheme.{0}} {M : X.Modules}
    (hM : Invertible.Scheme.Modules.IsInvertible M) (a : M ⟶ 𝟙_ X.Modules) [Mono a] :
    (β_ M M).hom = 𝟙 (M ⊗ M) := by
  let e := InvertibleTensorEquivalence.invertibleTensorEquivalence M hM
  let : (tensorLeft M).IsEquivalence := e.isEquivalence_functor
  let : Mono (M ◁ a) := inferInstanceAs (Mono ((tensorLeft M).map a))
  have h₁ : a ▷ (𝟙_ X.Modules) = (ρ_ M).hom ≫ a ≫ (ρ_ (𝟙_ X.Modules)).inv := by
    rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let : Mono (a ▷ (𝟙_ X.Modules)) := h₁.symm ▸ inferInstance
  have h₂ : a ⊗ₘ a = (M ◁ a) ≫ (a ▷ (𝟙_ X.Modules)) := by
    rw [tensorHom_def']
  let : Mono (a ⊗ₘ a) := h₂.symm ▸ inferInstance
  apply (cancel_mono (a ⊗ₘ a)).mp
  have h := braiding_naturality a a
  rw [braiding_tensorUnit_right,← unitors_equal,Iso.hom_inv_id,Category.comp_id] at h
  exact h.symm.trans (Category.id_comp _).symm

#print axioms mono_of_invertible_restrict_isIso
#print axioms invertible_selfBraiding_of_mono_to_unit

end
end MumfordUpstream

import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.AlgebraicExteriorPushforwardSquare

/-! Changing the structural map of the target through equality leaves
ordinary exterior pullback unchanged on the fixed source. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

theorem exteriorModuleSheafToPushforward_structureChange_fixedSource {X : Scheme.{0}}
    {U : Over complexBase} {a b : X ⟶ complexBase} (h : a = b)
    (f : U ⟶ Over.mk a) (g : U ⟶ Over.mk b) (w : f.left = g.left) (q : ℕ) :
    exteriorModuleSheafToPushforward f q ≫
      (Scheme.Modules.pushforwardCongr w).hom.app (exteriorModuleSheaf U q) =
    exteriorStructureChange h q ≫ exteriorModuleSheafToPushforward g q := by
  subst b
  have w' : f = g := Over.OverMorphism.ext w
  subst g
  simp only [exteriorStructureChange,eqToHom_refl,Category.id_comp]
  have e : (Scheme.Modules.pushforwardCongr w).hom.app (exteriorModuleSheaf U q) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro W
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    change (exteriorModuleSheaf U q).presheaf.map (𝟙 (op (f.left ⁻¹ᵁ W))) =
      𝟙 ((exteriorModuleSheaf U q).presheaf.obj (op (f.left ⁻¹ᵁ W)))
    exact (exteriorModuleSheaf U q).presheaf.map_id _
  rw [e,Category.comp_id]

#print axioms exteriorModuleSheafToPushforward_structureChange_fixedSource

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

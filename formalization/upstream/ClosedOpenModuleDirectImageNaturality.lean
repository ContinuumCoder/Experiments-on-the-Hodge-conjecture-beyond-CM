import MumfordUpstream.ClosedOpenModuleDirectImage

/-! The algebraic restriction of a closed direct image commutes with
postcomposition on the actual closed coefficient module. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev P {X Y : Scheme.{0}} (f : X ⟶ Y) := Scheme.Modules.pushforward f

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  (u : D ⟶ C) (h : j ≫ f.left = u ≫ i)

private abbrev R := Scheme.Modules.restrictAdjunction f.left

theorem closedOpenModuleDirectImage_adjunct_postcomp
    {M : C.Modules} {N N' : D.Modules} (m : M ⟶ (P u).obj N) (n : N ⟶ N') :
    (R f).homEquiv _ _ (closedOpenModuleDirectImage f i j u h m) ≫
      (P f.left).map ((P j).map n) =
    (R f).homEquiv _ _ (closedOpenModuleDirectImage f i j u h (m ≫ (P u).map n)) := by
  let e := Scheme.Modules.pushforwardComp u i ≪≫ Scheme.Modules.pushforwardCongr h.symm ≪≫
    (Scheme.Modules.pushforwardComp j f.left).symm
  have he := e.hom.naturality n
  change (P i).map ((P u).map n) ≫ e.hom.app N' =
    e.hom.app N ≫ (P f.left).map ((P j).map n) at he
  rw [closedOpenModuleDirectImage_adjunct,closedOpenModuleDirectImage_adjunct]
  change ((P i).map m ≫ e.hom.app N) ≫ (P f.left).map ((P j).map n) =
    (P i).map (m ≫ (P u).map n) ≫ e.hom.app N'
  rw [Category.assoc,← he,(P i).map_comp,Category.assoc]

#print axioms closedOpenModuleDirectImage_adjunct_postcomp

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

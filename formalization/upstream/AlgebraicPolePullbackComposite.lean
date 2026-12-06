import MumfordUpstream.AlgebraicPolePullbackStructureTransport

/-! Restricting a double-pole section and pulling it back to the common
complement commutes with the two equal structural morphisms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance polePullbackUnifiedMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) :=
  Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev Q {X D : Scheme.{0}} (a : X ⟶ complexBase) (c : D ⟶ X) (q : ℕ) :=
  exteriorModuleSheaf (Over.mk a) q ⊗ (P c ⊗ P c)

theorem doublePolePullback_structureChange_atComposite {X Z D : Scheme.{0}} (W : Z.Opens)
    {a b : X ⟶ complexBase} {y z : W.toScheme ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t)
    {M : Z.Modules} (r : M.restrict W.ι ⟶ exteriorModuleSheaf (Over.mk y) q) (v : Γ(M,⊤))
    (hr : r.app ⊤ (M.val.map (homOfLE le_top).op v) =
      (exteriorModuleSheafToPushforward p q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s))
    {f : M ⟶ (Scheme.Modules.pushforward W.ι).obj (exteriorModuleSheaf (Over.mk y) q)}
    {k : M ⟶ (Scheme.Modules.pushforward W.ι).obj (exteriorModuleSheaf (Over.mk z) q)}
    (hk : k = modulePushforwardComposite W.ι f (exteriorStructureChange hY q))
    (hf : f = (Scheme.Modules.restrictAdjunction W.ι).homEquiv _ _ r) :
    k.app ⊤ v = (exteriorModuleSheafToPushforward p' q).app ⊤
      (ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q t) := by
  subst k
  subst f
  subst b
  subst z
  obtain rfl := eq_of_heq hst
  have hp : p = p' := Over.OverMorphism.ext hP
  subst p'
  rw [show exteriorStructureChange (rfl : y = y) q = 𝟙 _ from rfl]
  unfold modulePushforwardComposite
  rw [(Scheme.Modules.pushforward W.ι).map_id,Category.comp_id]
  rw [moduleOpenAdjunct_app_top]
  exact hr

#print axioms doublePolePullback_structureChange_atComposite

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

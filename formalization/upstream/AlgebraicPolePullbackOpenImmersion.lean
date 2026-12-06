import MumfordUpstream.AlgebraicPolePullbackComposite

/-! The top pole comparison along an arbitrary open immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance openImmersionPolePullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) :=
  Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev Q {X D : Scheme.{0}} (a : X ⟶ complexBase) (c : D ⟶ X) (q : ℕ) :=
  exteriorModuleSheaf (Over.mk a) q ⊗ (P c ⊗ P c)

theorem moduleOpenImmersionAdjunct_app_top {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {N : X.Modules} (r : M.restrict j ⟶ N) (s : Γ(M,⊤)) :
    ((Scheme.Modules.restrictAdjunction j).homEquiv _ _ r).app ⊤ s =
      r.app ⊤ (M.val.map (homOfLE le_top).op s) := by
  let a := Scheme.Modules.restrictAdjunction j
  let p : Γ(M,j ''ᵁ (⊤ : X.Opens)) := M.val.map (homOfLE le_top).op s
  have hU := Scheme.Modules.restrictAdjunction_unit_app_app (f := j) M (⊤ : Y.Opens)
  rw [a.homEquiv_unit]
  change r.app ⊤ ((a.unit.app M).app ⊤ s) = r.app ⊤ p
  apply congrArg (r.app ⊤)
  exact ConcreteCategory.congr_hom hU s

#print axioms moduleOpenImmersionAdjunct_app_top

theorem doublePolePullback_structureChange_atOpenImmersion {X Z D U : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    {a b : X ⟶ complexBase} {y z : U ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t)
    {M : Z.Modules} (r : M.restrict j ⟶ exteriorModuleSheaf (Over.mk y) q) (v : Γ(M,⊤))
    (hr : r.app ⊤ (M.val.map (homOfLE le_top).op v) =
      (exteriorModuleSheafToPushforward p q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s))
    {f : M ⟶ (Scheme.Modules.pushforward j).obj (exteriorModuleSheaf (Over.mk y) q)}
    {k : M ⟶ (Scheme.Modules.pushforward j).obj (exteriorModuleSheaf (Over.mk z) q)}
    (hk : k = modulePushforwardComposite j f (exteriorStructureChange hY q))
    (hf : f = (Scheme.Modules.restrictAdjunction j).homEquiv _ _ r) :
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
  rw [(Scheme.Modules.pushforward j).map_id,Category.comp_id]
  rw [moduleOpenImmersionAdjunct_app_top]
  exact hr

#print axioms doublePolePullback_structureChange_atOpenImmersion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

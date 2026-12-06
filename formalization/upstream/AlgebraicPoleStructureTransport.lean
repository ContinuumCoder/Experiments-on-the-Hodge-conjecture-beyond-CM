import MumfordUpstream.ExteriorStructureTransport
import MumfordUpstream.OrdinaryDoublePoleGlobalRealization

/-! Algebraic restriction of exterior sections and of a double-pole
section commutes with transport along equal structural maps. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

local instance algebraicPoleStructureMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

theorem exteriorPullback_top_structureChange {X Y : Scheme.{0}}
    {aX bX : X ⟶ complexBase} {aY bY : Y ⟶ complexBase}
    (hX : aX = bX) (hY : aY = bY) (p : Over.mk aX ⟶ Over.mk aY) (p' : Over.mk bX ⟶ Over.mk bY)
    (h : p.left = p'.left) (q : ℕ) (u : Γ(exteriorModuleSheaf (Over.mk aY) q,⊤)) :
    (exteriorStructureChange hX q).app ⊤ ((exteriorModuleSheafToPushforward p q).app ⊤ u) =
      (exteriorModuleSheafToPushforward p' q).app ⊤ ((exteriorStructureChange hY q).app ⊤ u) := by
  subst bX
  subst bY
  have hp : p = p' := Over.OverMorphism.ext h
  subst p'
  rfl

private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) :=
  Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)

private abbrev Q {X D : Scheme.{0}} (a : X ⟶ complexBase) (c : D ⟶ X) (q : ℕ) :=
  exteriorModuleSheaf (Over.mk a) q ⊗ (P c ⊗ P c)

theorem ordinaryDoublePoleGlobalAlgebraic_structureChange {X D : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) (c : D ⟶ X) [QuasiCompact c] (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t) :
    (exteriorStructureChange (congrArg (V.ι ≫ ·) h) q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s) =
      ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q t := by
  subst b
  obtain rfl := eq_of_heq hst
  rfl

#print axioms exteriorPullback_top_structureChange
#print axioms ordinaryDoublePoleGlobalAlgebraic_structureChange

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

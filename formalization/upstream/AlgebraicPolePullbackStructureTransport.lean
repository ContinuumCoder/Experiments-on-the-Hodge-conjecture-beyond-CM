import MumfordUpstream.AlgebraicPoleStructureTransport
import MumfordUpstream.ExteriorComplementTopSections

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

local instance polePullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) :=
  Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev Q {X D : Scheme.{0}} (a : X ⟶ complexBase) (c : D ⟶ X) (q : ℕ) :=
  exteriorModuleSheaf (Over.mk a) q ⊗ (P c ⊗ P c)

theorem doublePolePullback_structureChange {X Y D : Scheme.{0}}
    {a b : X ⟶ complexBase} {y z : Y ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t) :
    (exteriorStructureChange hY q).app ⊤ ((exteriorModuleSheafToPushforward p q).app ⊤
      (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s)) =
    (exteriorModuleSheafToPushforward p' q).app ⊤
      (ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q t) := by
  subst b
  subst z
  obtain rfl := eq_of_heq hst
  have hp : p = p' := Over.OverMorphism.ext hP
  subst p'
  rfl

#print axioms doublePolePullback_structureChange

/-- Compare a native readout obtained by transporting a prescribed readout
on the original complement. -/
theorem doublePolePullback_structureChange_readout {X Y D : Scheme.{0}}
    {a b : X ⟶ complexBase} {y z : Y ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t)
    (u : Γ(exteriorModuleSheaf (Over.mk y) q,⊤)) (w : Γ(exteriorModuleSheaf (Over.mk z) q,⊤))
    (hu : u = (exteriorModuleSheafToPushforward p q).app ⊤
      (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s))
    (hw : w = (exteriorStructureChange hY q).app ⊤ u) :
    w = (exteriorModuleSheafToPushforward p' q).app ⊤
      (ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q t) :=
  hw.trans ((congrArg ((exteriorStructureChange hY q).app ⊤) hu).trans
    (doublePolePullback_structureChange hX hY c V hV hc p p' hP q s t hst))

#print axioms doublePolePullback_structureChange_readout

theorem doublePolePullback_structureChange_adjunct {X Z D : Scheme.{0}} (W : Z.Opens)
    {a b : X ⟶ complexBase} {y z : W.toScheme ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ) (s : Γ(Q a c q,⊤)) (t : Γ(Q b c q,⊤)) (hst : HEq s t)
    {M : Z.Modules} (r : M.restrict W.ι ⟶ exteriorModuleSheaf (Over.mk y) q) (v : Γ(M,⊤))
    (hr : r.app ⊤ (M.val.map (homOfLE le_top).op v) =
      (exteriorModuleSheafToPushforward p q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s)) :
    (exteriorStructureChange hY q).app ⊤
      (((Scheme.Modules.restrictAdjunction W.ι).homEquiv _ _ r).app ⊤ v) =
      (exteriorModuleSheafToPushforward p' q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q t) := by
  let k := (exteriorStructureChange hY q).app ⊤
  exact doublePolePullback_structureChange_readout hX hY c V hV hc p p' hP q s t hst _ _ hr
    (congrArg k (moduleOpenAdjunct_app_top W r v))

#print axioms doublePolePullback_structureChange_adjunct


end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

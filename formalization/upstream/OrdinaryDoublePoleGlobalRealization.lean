import MumfordUpstream.CartierPoleComplementRestriction

/-! The ordinary holomorphic form defined by a global algebraic pole
section on the actual native complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance ordinaryGlobalPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)

private abbrev U := (cartierComplementInclusion Z V).left
private abbrev P := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev Q (q : ℕ) := exteriorModuleSheaf Z q ⊗ (P Z c ⊗ P Z c)
private abbrev B := Over.mk (V.ι ≫ Z.hom)

include hV in
/-- The original coefficient, realized as a regular exterior form on the
canonical algebraic complement. -/
def ordinaryDoublePoleGlobalAlgebraic
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (q : ℕ) (s : Γ(Q Z c q,⊤)) : Γ(exteriorModuleSheaf (B Z V) q,⊤) :=
  (ordinaryDoublePoleComplementIso Z c V hV hI q).hom.val.app (op ⊤)
    ((Q Z c q).val.map (homOfLE le_top).op s)

include hV in
theorem ordinaryDoublePoleGlobalAlgebraic_restrict
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (q : ℕ) (s : Γ(Q Z c q,⊤)) (W : V.toScheme.Opens) :
    (exteriorModuleSheaf (B Z V) q).val.map (homOfLE (le_top : W ≤ ⊤)).op
        (ordinaryDoublePoleGlobalAlgebraic Z c V hV hI q s) =
      (ordinaryDoublePoleComplementIso Z c V hV hI q).hom.val.app (op W)
        ((Q Z c q).val.map (homOfLE le_top).op s) := by
  let L := Q Z c q
  let U := V.ι ''ᵁ (⊤ : V.toScheme.Opens)
  let T := V.ι ''ᵁ W
  let f := (ordinaryDoublePoleComplementIso Z c V hV hI q).hom
  let i := (homOfLE (le_top : W ≤ ⊤)).op
  let a := (homOfLE (le_top : U ≤ (⊤ : Z.left.Opens))).op
  let b := (homOfLE (V.ι.image_mono (le_top : W ≤ ⊤))).op
  let e := (homOfLE (le_top : T ≤ (⊤ : Z.left.Opens))).op
  have h := PresheafOfModules.naturality_apply f.val i (L.val.map a s)
  change f.val.app (op W) (L.val.map b (L.val.map a s)) = _ at h
  have he : L.val.map b (L.val.map a s) = L.val.map e s := by
    have hab : a ≫ b = e := Subsingleton.elim _ _
    rw [← hab,L.val.map_comp]
    rfl
  exact h.symm.trans (congrArg (f.val.app (op W)) he)

variable [IsIntegral (Over.mk (V.ι ≫ Z.hom)).left] [Smooth (Over.mk (V.ι ≫ Z.hom)).hom]

include hV in
/-- The algebraic section is restricted by the Cartier complement
map and sent to the actual analytic de Rham forms on that open. -/
def ordinaryDoublePoleGlobalHolomorphic
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (q : ℕ) (s : Γ(Q Z c q,⊤)) :
    Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel (Over.mk (V.ι ≫ Z.hom)))
      (Open.AffineIsoEvaluation.analyticOpen (Over.mk (V.ι ≫ Z.hom)) ⊤) q := by
  let w := ordinaryDoublePoleGlobalAlgebraic Z c V hV hI q s
  exact (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (B Z V) q).app ⊤ w

#print axioms ordinaryDoublePoleGlobalHolomorphic
#print axioms ordinaryDoublePoleGlobalAlgebraic_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

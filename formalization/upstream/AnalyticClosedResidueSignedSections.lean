import MumfordUpstream.AnalyticClosedCochainReadout

/-! A signed identity of closed holomorphic forms gives the same identity
for the actual additive residue cochain terms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (f : X ⟶ Y) (W : Opens (schemeComplexPoints Y))
private abbrev K := analyticClosedHolomorphicCochains f
private abbrev E := RegularSmoothness.NativeModel X
private abbrev B := AddCommGrpCat.{0}
private abbrev G (q : ℕ) := analyticClosedHolomorphicSections f W q

variable (L : CochainComplex ((schemeComplexPointsFunctor.obj Y).Sheaf B) ℕ)
  (ρ : ∀ q : ℕ, L.X (q+1) ⟶ (K f).X q)
  (r : ∀ q : ℕ, (L.X (q+1)).presheaf.obj (op W) →
    DeRhamComplex.forms (E (X := X)) (preimageOpen f W) q)

theorem analyticClosedResidueSigned_section (q : ℕ)
    (hRead : ∀ (n : ℕ) (a : (L.X (n+1)).presheaf.obj (op W)),
      (ρ n).hom.app (op W) a = (G f W n).hom (r n a))
    (hS : ∀ a : (L.X (q+1)).presheaf.obj (op W),
      r (q+1) ((L.d (q+1) (q+2)).hom.app (op W) a) =
        -DeRhamComplex.differential (E (X := X)) (preimageOpen f W) q (r q a)) :
    (L.d (q+1) (q+2) ≫ ρ (q+1)).hom.app (op W) =
      (ρ q ≫ (-(K f).d q (q+1))).hom.app (op W) := by
  apply ConcreteCategory.hom_ext
  intro a
  let b := (L.d (q+1) (q+2)).hom.app (op W) a
  let s := (G f W (q+1)).hom
  let d := ((K f).d q (q+1)).hom.app (op W)
  have h₀ : s (DeRhamComplex.differential (E (X := X)) (preimageOpen f W) q (r q a)) =
      d ((G f W q).hom (r q a)) := (analyticClosedHolomorphicCochains_d_readout f W q (r q a)).symm
  change (ρ (q+1)).hom.app (op W) b = -d ((ρ q).hom.app (op W) a)
  exact (hRead (q+1) b).trans ((congrArg s (hS a)).trans ((s.hom.map_neg _).trans
    ((congrArg Neg.neg h₀).trans (congrArg (fun z => -d z) (hRead q a).symm))))

#print axioms analyticClosedResidueSigned_section

theorem analyticClosedResidueSigned_section_of_empty [IsEmpty (preimageOpen f W)] (q : ℕ) :
    (L.d (q+1) (q+2) ≫ ρ (q+1)).hom.app (op W) =
      (ρ q ≫ (-(K f).d q (q+1))).hom.app (op W) := by
  let a (n : ℕ) (v : (L.X (n+1)).presheaf.obj (op W)) :=
    (G f W n).inv ((ρ n).hom.app (op W) v)
  apply analyticClosedResidueSigned_section f W L ρ a q
  · intro n v
    exact (ConcreteCategory.congr_hom (G f W n).inv_hom_id _).symm
  · intro v
    exact analyticClosedHolomorphicForms_ext_empty f W (q+1) _ _

#print axioms analyticClosedResidueSigned_section_of_empty

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

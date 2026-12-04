import MumfordUpstream.ProperModificationOpenImage
import Mumford.OddRestrictionTateQuotient

/-! The degree-four restriction through a common marked open depends
only on the strict-support contribution of the compact cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Limits Set Topology
open Mumford Mumford.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) := Basic.singularCohomology Q X 4
private abbrev points := schemeComplexPointsFunctor.obj
private abbrev pmap {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) := (Functor.singularCohomologyPullback Q f 4).hom

/-- The restriction form of the projective decomposition theorem in
middle degree for a fourfold with isolated singularities. On a smooth
dense open on which the proper map is an isomorphism, the contribution
with full support is the image of interior cohomology of the smooth locus. -/
def IsolatedFourfoldDecompositionImage : Prop :=
  ∀ {Z U T : CS} (j : U ⟶ Z) (k : T ⟶ U)
    (_hZ : IsIntegral Z.left) (_hP : IsProper Z.hom)
    (_hU : IsOpenImmersion j.left) (_hReg : Smooth U.hom)
    (_hSing : ((range (pmap j))ᶜ : Set (points Z)).Finite)
    (_hT : Nonempty T.left) (_hOpen : IsOpenImmersion k.left)
    (D : Variety) (_hD : D.complexDimension = 4)
    (f : D.toOver ⟶ Z) (r : T ⟶ D.toOver)
    (_hProper : IsProper f.left) (_hCart : IsPullback (𝟙 T.left) r.left (k ≫ j).left f.left),
    (pull (pmap r)).range ≤
      ((compactSupportedCohomologyForget Q (points U) 4).hom.range).map (pull (pmap k))

private theorem pull_range_le_of_factor {U V : TopCat.{0}} (j : U ⟶ V)
    {I : Type} [AddCommGroup I] [Module ℚ I]
    (a : I →ₗ[ℚ] H V) (R : Submodule ℚ (H V)) (hR : a.range = R) :
    R.map (pull j) ≤ ((pull j).comp a).range := by
  rintro _ ⟨x,hx,rfl⟩
  rw [← hR] at hx
  obtain ⟨v,rfl⟩ := hx
  exact ⟨v,rfl⟩

/-- The compact Betti restriction from the smooth model lifts through
the native cubic intersection cohomology on the common open. -/
theorem range_le_cubicIH_on_commonOpen
    (dep : IsolatedFourfoldDecompositionImage) {Z U T : CS}
    (j : U ⟶ Z) (k : T ⟶ U)
    (hZ : IsIntegral Z.left) (hP : IsProper Z.hom)
    (hU : IsOpenImmersion j.left) (hReg : Smooth U.hom)
    (hSing : ((range (pmap j))ᶜ : Set (points Z)).Finite)
    (hT : Nonempty T.left) (hOpen : IsOpenImmersion k.left)
    (D W : Variety) (hD : D.complexDimension = 4) (hW : W.complexDimension = 4)
    (f : D.toOver ⟶ Z) (g : D.toOver ⟶ W.toOver)
    (r : T ⟶ D.toOver) (v : T ⟶ W.toOver)
    [IsOpenImmersion r.left] [IsOpenImmersion v.left]
    (hProper : IsProper f.left) (hProperW : IsProper g.left)
    (hCart : IsPullback (𝟙 T.left) r.left (k ≫ j).left f.left)
    (hCartW : IsPullback (𝟙 T.left) r.left v.left g.left)
    (hη : g.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hDegree : g.left.residueDegree (genericPoint D.carrier) ≠ 0)
    {I : Type} [AddCommGroup I] [Module ℚ I] (a : I →ₗ[ℚ] H (points U))
    (hInt : a.range = (compactSupportedCohomologyForget Q (points U) 4).hom.range) :
    (pull (pmap v)).range ≤ ((pull (pmap k)).comp a).range := by
  have hD' : 4 + 4 = 2 * D.complexDimension := by rw [hD]
  have hW' : 4 + 4 = 2 * W.complexDimension := by rw [hW]
  have he := restriction_range_eq_of_marked_properModification g r v hCartW hProperW
    hη hDegree 4 4 hD' hW'
  rw [← he]
  exact (dep j k hZ hP hU hReg hSing hT hOpen D hD f r hProper hCart).trans
    (pull_range_le_of_factor (pmap k) a _ hInt)

#print axioms range_le_cubicIH_on_commonOpen

end
end MumfordUpstream.CubicAmbientTopology

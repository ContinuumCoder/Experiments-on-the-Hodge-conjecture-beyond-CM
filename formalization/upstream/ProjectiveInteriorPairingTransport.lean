import MumfordUpstream.ProjectiveInteriorPairing
import MumfordUpstream.ProperOpenPushPull

/-! Functoriality of the middle compact-support pairing under the actual
orientation-preserving homeomorphisms of regular opens. -/

namespace MumfordUpstream.ProjectiveInteriorPairing

open CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.ProperOpenPushPull
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open CompactSupportCohomology ProperCompactSupportPullback ComplexManifoldTrace
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Hc (T : TopCat.{0}) (n : ℕ) := compactSupportedCohomology Q T n

variable {X Y : Variety} {U : Opens X.analyticSpace} {V : Opens Y.analyticSpace}
  (f : TopCat.of U ⟶ TopCat.of V) (hf : IsProperMap f)

private theorem pullback_forget (x : Hc (TopCat.of V) 4) :
    middleForget X U (compactSupportedCohomologyProperPullback Q f hf 4 x) =
      Functor.singularCohomologyPullback Q f 4 (middleForget Y V x) := by
  exact ConcreteCategory.congr_hom (compactSupportedCohomologyProperPullback_forget Q f hf 4) x

/-- Actual singular pullback carries the image of compact supports into
the corresponding image on the source. -/
def middlePullback : (middleForget Y V).range →ₗ[ℚ] (middleForget X U).range :=
  ((Functor.singularCohomologyPullback Q f 4).hom.comp (middleForget Y V).range.subtype).codRestrict
    (middleForget X U).range (by
      intro x
      obtain ⟨b,hb⟩ := x.property
      refine ⟨compactSupportedCohomologyProperPullback Q f hf 4 b,?_⟩
      change middleForget X U (compactSupportedCohomologyProperPullback Q f hf 4 b) =
        Functor.singularCohomologyPullback Q f 4 x.val
      rw [pullback_forget f hf b, hb])

theorem middlePullback_rangeRestrict (b : Hc (TopCat.of V) 4) :
    middlePullback f hf ((middleForget Y V).rangeRestrict b) =
      (middleForget X U).rangeRestrict (compactSupportedCohomologyProperPullback Q f hf 4 b) :=
  Subtype.ext (pullback_forget f hf b).symm

private abbrev middleDegree (W : Variety) (h : W.complexDimension = 4) :
    4 + 4 = 2 * W.complexDimension := by rw [h]

/-- A proper map preserving the normalized top trace preserves the form
on the actual middle compact-support image. -/
theorem middlePairing_properPullback (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hTrace : ∀ c : Hc (TopCat.of V) (4 + 4),
      complexManifoldTrace X.complexDimension (M := U)
        (eqToHom (congrArg (Hc (TopCat.of U)) (middleDegree X hX))
          (compactSupportedCohomologyProperPullback Q f hf (4 + 4) c)) =
      complexManifoldTrace Y.complexDimension (M := V)
        (eqToHom (congrArg (Hc (TopCat.of V)) (middleDegree Y hY)) c))
    (x y : (middleForget Y V).range) :
    middlePairing X hX U (middlePullback f hf x) (middlePullback f hf y) =
      middlePairing Y hY V x y := by
  obtain ⟨b,rfl⟩ := (middleForget Y V).surjective_rangeRestrict y
  rw [middlePullback_rangeRestrict f hf b, middlePairing_range_trace, middlePairing_range_trace]
  have hCup := properPullback_rightCup f hf 4 4 b x.val
  change complexManifoldTrace X.complexDimension (M := U)
    (eqToHom (congrArg (Hc (TopCat.of U)) (middleDegree X hX))
      (compactCohomologyRightCup (TopCat.of U) 4 4
        (Functor.singularCohomologyPullback Q f 4 x.val)
        (compactSupportedCohomologyProperPullback Q f hf 4 b))) = _
  rw [← hCup]
  exact hTrace _

private abbrev homeoIso (e : U ≃ₜ V) : TopCat.of U ≅ TopCat.of V :=
  TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e

/-- The transport on compact-support images induced by an actual
homeomorphism of regular opens. -/
def middleHomeomorph (e : U ≃ₜ V) :
    (middleForget Y V).range ≃ₗ[ℚ] (middleForget X U).range := by
  let iso := homeoIso e
  let g := middlePullback iso.hom e.isProperMap
  let h := middlePullback iso.inv e.symm.isProperMap
  apply LinearEquiv.ofLinearMap g h
  · ext x
    have he := Functor.singularCohomologyPullback_comp Q iso.hom iso.inv 4
    rw [iso.hom_inv_id,Functor.singularCohomologyPullback_id] at he
    exact (ConcreteCategory.congr_hom he x.val).symm
  · ext x
    have he := Functor.singularCohomologyPullback_comp Q iso.inv iso.hom 4
    rw [iso.inv_hom_id,Functor.singularCohomologyPullback_id] at he
    exact (ConcreteCategory.congr_hom he x.val).symm

/-- Orientation-preserving marked homeomorphisms give actual isometries
of the symmetric interior forms. -/
theorem middleHomeomorph_isometry (e : U ≃ₜ V)
    (hX : X.complexDimension = 4) (hY : Y.complexDimension = 4)
    (hTrace : ∀ c : Hc (TopCat.of V) (4 + 4),
      complexManifoldTrace X.complexDimension (M := U)
        (eqToHom (congrArg (Hc (TopCat.of U)) (middleDegree X hX))
          (compactSupportedCohomologyProperPullback Q (homeoIso e).hom e.isProperMap (4 + 4) c)) =
      complexManifoldTrace Y.complexDimension (M := V)
        (eqToHom (congrArg (Hc (TopCat.of V)) (middleDegree Y hY)) c))
    (x y : (middleForget Y V).range) :
    middlePairing X hX U (middleHomeomorph e x) (middleHomeomorph e y) =
      middlePairing Y hY V x y :=
  middlePairing_properPullback (homeoIso e).hom e.isProperMap hX hY hTrace x y

#print axioms middlePairing_properPullback
#print axioms middleHomeomorph_isometry

end
end MumfordUpstream.ProjectiveInteriorPairing

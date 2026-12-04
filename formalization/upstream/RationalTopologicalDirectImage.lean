import Mumford.DeligneIntersectionBoundary
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness
import OAI.AlgebraicGeometry.SheafCohomology.ClosedImmersion

/-! # Exactness properties of rational inverse and direct images -/

namespace MumfordUpstream.RationalTopologicalDirectImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.PushforwardSheafStalk.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ

local instance rationalHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _

local instance rationalPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (rationalSheafPushforward f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

local instance rationalPullbackAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback C f).Additive := (TopCat.Sheaf.pullbackPushforwardAdjunction C f).left_adjoint_additive

local instance rationalStalkAdditive {X : TopCat.{0}} (x : X) : (rationalStalkFunctor x).Additive := by
  unfold rationalStalkFunctor
  infer_instance

/-- The stalk of a rational inverse image is the actual source stalk at its image point. -/
def stalkRationalPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    rationalStalkFunctor (f x) ≅ TopCat.Sheaf.pullback C f ⋙ rationalStalkFunctor x := by
  let F := TopCat.Presheaf.pullback C f
  let G := TopCat.Presheaf.stalkFunctor C x
  let K := Opens.grothendieckTopology X
  let a := (TopCat.Sheaf.pullbackIso C f)
  let e : rationalStalkFunctor (f x) ≅ TopCat.Sheaf.forget C Y ⋙ F ⋙ G :=
    NatIso.ofComponents (fun A => TopCat.Presheaf.stalkPullbackIso C f A.presheaf x) (fun {_ _} u =>
      OAI.AlgebraicGeometry.SheafCohomology.ClosedImmersion.ProjectiveVanishing.TopCat.stalkPullbackHom_naturality f u.hom x)
  let η : G ≅ presheafToSheaf K C ⋙ rationalStalkFunctor x :=
    NatIso.ofComponents (fun P => @asIso _ _ _ _ (G.map (toSheafify K P))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) x C P)) (fun {A B} u => by
      change G.map u ≫ G.map (toSheafify K B) = G.map (toSheafify K A) ≫ G.map (sheafifyMap K u)
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (toSheafify_naturality K u))
  exact e ≪≫ Functor.isoWhiskerLeft (TopCat.Sheaf.forget C Y) (Functor.isoWhiskerLeft F η) ≪≫
    Functor.isoWhiskerRight a.symm (rationalStalkFunctor x)

/-- Ordinary rational inverse image is exact for every continuous map. -/
theorem rationalPullback_exact {X Y : TopCat.{0}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback C f) ∧ PreservesFiniteColimits (TopCat.Sheaf.pullback C f) := by
  let P := TopCat.Sheaf.pullback C f
  apply (P.exact_tfae.out 2 4).mp
  intro S hS
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  have e := S.mapNatIso (stalkRationalPullbackIso f x)
  exact (ShortComplex.exact_iff_of_iso e).mp ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hS (f x))

/-- Direct image of rational sheaves preserves injectives, as inverse image is exact. -/
theorem rationalPushforward_preservesInjectives {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (rationalSheafPushforward f).PreservesInjectiveObjects := by
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback C f) := (rationalPullback_exact f).1
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction C f)

/-- The canonical direct-image stalk comparison on any embedding. -/
def stalkRationalPushforwardIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsInducing f) (x : X) :
    rationalSheafPushforward f ⋙ rationalStalkFunctor (f x) ≅ rationalStalkFunctor x :=
  NatIso.ofComponents (fun A => @asIso _ _ _ _ (A.presheaf.stalkPushforward C f x)
    (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing C hf A.presheaf x))
    (fun {_ _} u => sheafStalkPushforward_naturality f u x)

/-- Rational direct image by a closed embedding is exact. -/
theorem rationalClosedPushforward_exact {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f) :
    PreservesFiniteLimits (rationalSheafPushforward f) ∧ PreservesFiniteColimits (rationalSheafPushforward f) := by
  let P := rationalSheafPushforward f
  apply (P.exact_tfae.out 2 4).mp
  intro S hS
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    have e := S.mapNatIso (stalkRationalPushforwardIso f hf.isEmbedding.isInducing x)
    exact (ShortComplex.exact_iff_of_iso e).mpr ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hS x)
  · exact ShortComplex.exact_of_isZero_X₂ _ (closedPushforwardSheaf_stalk_isZero f hf S.X₂ y hy)

#print axioms rationalPushforward_preservesInjectives
#print axioms rationalClosedPushforward_exact

end

end MumfordUpstream.RationalTopologicalDirectImage

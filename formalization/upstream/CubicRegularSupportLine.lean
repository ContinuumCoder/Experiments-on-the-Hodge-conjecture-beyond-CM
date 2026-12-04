import MumfordUpstream.CubicNormalSupportSheaf
import MumfordUpstream.CubicRegularAmbient
import MumfordUpstream.RationalTopologicalDirectImage

/-! # The rational orientation line of the regular cubic -/

namespace MumfordUpstream.CubicRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.RationalTopologicalDirectImage
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalPreservesFilteredColimits : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _

private abbrev U := ambientRegularOpen
private abbrev k := U.inclusion'
private abbrev i := regularCubicInclusion
private abbrev R := TopCat.Sheaf.pullback C k
private abbrev F := (rationalSheafPushforward i).obj (constantRationalSheaf cubicRegularTop)
private abbrev H := (ambientDivisorCohomologySheaf 2)

private theorem openImagePreimage {X : TopCat.{0}} (V : Opens X) (W : Opens (TopCat.of V)) :
    (Opens.map V.inclusion').obj (V.isOpenEmbedding.functor.obj W) = W := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

def openPullbackPushforwardIso {X : TopCat.{0}} (V : Opens X) (G : RationalSheaves (TopCat.of V)) :
    (TopCat.Sheaf.pullback C V.inclusion').obj ((rationalSheafPushforward V.inclusion').obj G) ≅ G := by
  let e := V.isOpenEmbedding.sheafPullbackIso C
  let S := (V.isOpenEmbedding.sheafPullback C).obj ((rationalSheafPushforward V.inclusion').obj G)
  let h : S.presheaf ≅ G.presheaf := NatIso.ofComponents (fun W =>
    G.presheaf.mapIso (eqToIso (congrArg op (openImagePreimage V W.unop)))) (fun {_ _} u => by
      change G.presheaf.map _ ≫ G.presheaf.map _ = G.presheaf.map _ ≫ G.presheaf.map _
      rw [← G.presheaf.map_comp, ← G.presheaf.map_comp]
      congr 1)
  exact e.app ((rationalSheafPushforward V.inclusion').obj G) ≪≫
    ⟨⟨h.hom⟩, ⟨h.inv⟩, Sheaf.hom_ext_iff.mpr h.hom_inv_id, Sheaf.hom_ext_iff.mpr h.inv_hom_id⟩

/-- Restriction from the ambient constant sheaf to the direct image of
the constants on the regular cubic. -/
def regularSourceRestriction : R.obj (constantRationalSheaf ambientTop) ⟶ F :=
  R.map (constantSheafRestriction (i ≫ k)) ≫ (openPullbackPushforwardIso U F).hom

private theorem stalkR_map_isIso {G L : RationalSheaves ambientTop} (m : G ⟶ L)
    (x : ambientRegularTop) (h : IsIso ((rationalStalkFunctor (k x)).map m)) :
    IsIso ((rationalStalkFunctor x).map (R.map m)) := by
  let e := stalkRationalPullbackIso k x
  let hm : IsIso ((rationalStalkFunctor (k x)).map m) := h
  have hh : (rationalStalkFunctor (k x)).map m ≫ e.hom.app L =
      e.hom.app G ≫ (rationalStalkFunctor x).map (R.map m) := e.hom.naturality m
  exact IsIso.of_isIso_fac_left hh.symm

private theorem regularSourceRestriction_stalk_isIso (x : cubicRegularTop) :
    IsIso ((rationalStalkFunctor (i x)).map regularSourceRestriction) := by
  let m := constantSheafRestriction (i ≫ k)
  have h : IsInducing (i ≫ k) :=
    U.isOpenEmbedding.isInducing.comp regularCubicInclusion_isClosedEmbedding.isEmbedding.isInducing
  have hm : IsIso ((rationalStalkFunctor (k (i x))).map m) := constantRestriction_stalk_isIso (i ≫ k) h x
  have hR := stalkR_map_isIso m (i x) hm
  change IsIso ((rationalStalkFunctor (i x)).map (R.map m ≫ (openPullbackPushforwardIso U F).hom))
  rw [Functor.map_comp]
  infer_instance

private theorem regularOrientation_quotients (x : ambientRegularTop) :
    (IsIso ((rationalStalkFunctor x).map regularSourceRestriction) ∧
      IsIso ((rationalStalkFunctor x).map (R.map compactCubicOrientationMap))) ∨
    (IsZero ((rationalStalkFunctor x).obj F) ∧ IsZero ((rationalStalkFunctor x).obj (R.obj H))) := by
  by_cases hx : x ∈ range i
  · obtain ⟨a, rfl⟩ := hx
    exact Or.inl ⟨regularSourceRestriction_stalk_isIso a,
      stalkR_map_isIso compactCubicOrientationMap (i a) (compactCubicOrientationMap_stalk_isIso a.val a.property)⟩
  · have hx' : k x ∉ range witnessInclusion := by
      intro h
      apply hx
      rw [regularCubicInclusion_range]
      exact h
    exact Or.inr ⟨closedPushforwardSheaf_stalk_isZero i regularCubicInclusion_isClosedEmbedding _ _ hx,
      ((stalkRationalPullbackIso k x).app H).isZero_iff.mp (compactCubicRelativeStalk_isZero_off 2 (k x) hx')⟩

/-- On the ambient space with the two singular points removed, the actual degree-two
relative cohomology sheaf is the closed direct image of the constant sheaf on the regular cubic. -/
def compactCubicRegularSupportLineIso : F ≅ R.obj H :=
  moduleSheafLocalQuotientIso regularSourceRestriction (R.map compactCubicOrientationMap) regularOrientation_quotients

/-- The regular orientation quotient carries the constant class to the Thom class. -/
theorem compactCubicRegularSupportLineIso_comm :
    regularSourceRestriction ≫ compactCubicRegularSupportLineIso.hom = R.map compactCubicOrientationMap :=
  moduleSheafLocalQuotientIso_comm _ _ _

/-- The regular support line is the quotient of the ambient constants on the regular open. -/
theorem regularSourceRestriction_epi : Epi regularSourceRestriction :=
  moduleSheaf_localQuotient_epi _ _ regularOrientation_quotients

#print axioms compactCubicRegularSupportLineIso_comm
#print axioms regularSourceRestriction_epi
#print axioms compactCubicRegularSupportLineIso

end

end MumfordUpstream.CubicRegularSupportLine

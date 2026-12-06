import MumfordUpstream.FibreComponentDegreeZero
import MumfordUpstream.LocalSystemMonodromySection

/-! A global class nonzero on the top cohomology of each component of a
fibre gives finite monodromy on its fourth Betti direct image. -/

namespace MumfordUpstream

open CategoryTheory Limits TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford Mumford.SimplyConnectedLocalSheaf
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient
open MumfordUpstream.FamilyBettiPullback MumfordUpstream.FiniteCoverLocalSystem
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev S4 {X S : TopCat.{0}} (f : X ⟶ S) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4).obj (directImageConstant f)

private theorem transport_germBasis {S : TopCat.{0}} {A B : RationalSheaves S}
    (e : A ≅ B) (hB : HasLocalGermBasis B) : HasLocalGermBasis A := by
  intro x V hx
  obtain ⟨U,hxU,hUV,h⟩ := hB x V hx
  refine ⟨U,hxU,hUV,fun y hy => ?_⟩
  let P := TopCat.Sheaf.forget R S
  let T := TopCat.Presheaf.stalkFunctor R y
  have hn : germ A.obj U y hy ≫ T.map (P.map e.hom) =
      (P.map e.hom).app (Opposite.op U) ≫ germ B.obj U y hy :=
    TopCat.Presheaf.stalkFunctor_map_germ U y hy (P.map e.hom)
  let _ : IsIso (germ B.obj U y hy) := (ConcreteCategory.isIso_iff_bijective _).mpr (h y hy)
  let _ : IsIso ((P.map e.hom).app (Opposite.op U)) := inferInstance
  let _ : IsIso (germ A.obj U y hy ≫ T.map (P.map e.hom)) :=
    hn.symm ▸ inferInstanceAs (IsIso ((P.map e.hom).app (Opposite.op U) ≫ germ B.obj U y hy))
  let _ : IsIso (germ A.obj U y hy) := (isIso_comp_right_iff _ (T.map (P.map e.hom))).mp inferInstance
  exact ConcreteCategory.bijective_of_isIso _

/-- Multiplication by a single global top-degree normalizing class
identifies the fourth Betti direct image with a genuine finite-cover
coefficient local system. -/
theorem fourthDirectImage_finiteMonodromy_of_globalCup {X S : TopCat.{0}} [LocallyConnectedSpace S]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (f : X ⟶ S) [∀ s : S, LocallyConnectedSpace (fiberSpace f s)]
    [∀ s : S, CompactSpace (fiberSpace f s)]
    (I : InjectiveResolution (constantRationalSheaf X))
    (s : S) (frame : StalkMonodromyFullFaithful S s) (finite : FiniteCoverMonodromy s frame)
    (hProd : HasBasePreservingProductCharts f)
    (hBasis : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S) (ht : t ∈ U),
      U ≤ V ∧ Nonempty (ProductChart f t U ht))
    (a : Basic.singularCohomology Q X 4) (hFibre : ∀ t, IsIso (globalClassCupOnFibre f a t)) :
    ∃ hL : HasLocalGermBasis (S4 f), (Set.range (frame.representation _ hL)).Finite := by
  let B := rationalSheafPushforward (fibreComponentProjection f) |>.obj
    (constantRationalSheaf (TopCat.of (FibreComponents f)))
  let J := presheafToSheaf (Opens.grothendieckTopology S) R
  let u := J.map (globalClassCupBettiPresheaf f a)
  let _ : IsIso u := globalClassCupBettiSheaf_isIso f a hBasis hFibre
  let e : S4 f ≅ B :=
    targetBettiSheafIso f I ≪≫ (asIso u).symm ≪≫ componentCoverBettiSheafZeroIso f I
  have hCover := fibreComponentProjection_isCoveringMap f hProd
  have hB : HasLocalGermBasis B := pushforwardConstant_hasLocalGermBasis _ hCover
  let hL := transport_germBasis e hB
  refine ⟨hL,?_⟩
  let F := rationalStalkFunctor s
  let v := (F.map e.inv).hom
  exact finite_monodromy_of_surjective_coefficient (MonoidHom.id _) Function.surjective_id
    (frame.representation B hB) (frame.representation _ hL) v (frame.intertwines hB hL e.inv)
    (finite _ hCover (fibreComponentProjection_finite_fibres f) hB)
    (ConcreteCategory.bijective_of_isIso (F.map e.inv)).surjective

#print axioms fourthDirectImage_finiteMonodromy_of_globalCup

end

end MumfordUpstream


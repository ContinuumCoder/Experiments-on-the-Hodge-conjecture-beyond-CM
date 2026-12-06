import MumfordUpstream.CurveFibreClassContinuation

/-! Restrictions of a total-space Betti class are invariant under
the monodromy of the native higher direct image. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.FiberBettiStalk
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

local instance totalClassDerivedCategory (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)

theorem transport_fixed_of_global_betti {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace S]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ)
    (hL : HasLocalGermBasis (R f n))
    (hStalk : ∀ s, IsIso (stalkToFiberBetti f s n))
    (τ : LocalSystemPathTransport (R f n)) (hτ : IsLocalSectionTransport τ)
    (z : Basic.singularCohomology Q X n) (s : S) (η : Path.Homotopic.Quotient s s) :
    let v := totalCohomologyToDerivedStalk f I n s ((totalBettiSheafIso f I n).hom z)
    τ.along η v = v := by
  intro v
  let w : (𝟙 X) ≫ f = f ≫ (𝟙 S) := (Category.id_comp f).trans (Category.comp_id f).symm
  have hF (t : S) :
      fibreBaseChangeMap (f := f) (g := f) (a := 𝟙 X) (b := 𝟙 S) w t = 𝟙 (fiberSpace f t) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    rfl
  have hT (t : S) : Function.Bijective (fun u =>
      PB (fibreBaseChangeMap (f := f) (g := f) (a := 𝟙 X) (b := 𝟙 S) w t) n
        (stalkToFiberBetti f t n u)) := by
    have e : PB (fibreBaseChangeMap (f := f) (g := f) (a := 𝟙 X) (b := 𝟙 S) w t) n =
        𝟙 (Basic.singularCohomology Q (fiberSpace f t) n) := by
      rw [hF]
      exact Functor.singularCohomologyPullback_id Q _ n
    let : IsIso (stalkToFiberBetti f t n) := hStalk t
    rw [e]
    exact ConcreteCategory.bijective_of_isIso (stalkToFiberBetti f t n)
  have hV : PB (fibreBaseChangeMap (f := f) (g := f) (a := 𝟙 X) (b := 𝟙 S) w s) n
      (derivedStalkToFiberBetti f I n s v) = PB (fiberInclusion f s) n z := by
    rw [hF]
    change Functor.singularCohomologyPullback Q (𝟙 (fiberSpace f s)) n _ = _
    rw [Functor.singularCohomologyPullback_id]
    exact ConcreteCategory.congr_hom (totalCohomologyToDerivedStalk_fiber f I n s) z
  have h := transport_of_totalFibreClass w I n hL τ hτ z
    (fun t => by let : IsIso (stalkToFiberBetti f t n) := hStalk t
                 exact (ConcreteCategory.bijective_of_isIso (stalkToFiberBetti f t n)).injective)
    hT η v v hV hV
  have hMap : η.map (TopCat.Hom.hom (𝟙 S)) = η := by
    induction η using Quotient.inductionOn
    rfl
  rw [hMap] at h
  exact h

#print axioms transport_fixed_of_global_betti

end

end Mumford.CurveFiberStalk

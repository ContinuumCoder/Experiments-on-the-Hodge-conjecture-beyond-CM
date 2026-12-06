import MumfordUpstream.GlobalBettiCupDirectImage
import MumfordUpstream.TotalBettiClassesMonodromy
import MumfordUpstream.LocalSystemTransportNaturality

/-! Monodromy on the actual Betti group of a fibre fixes total-space
restrictions and respects cup with their restrictions. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.FiberBettiStalk
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.LocalSystemTransportNaturality MumfordUpstream.RationalLocalSystemMonodromy
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

local instance geometricMonodromyDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B (F : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q F n
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)

variable {X S : TopCat.{0}} {f : X ⟶ S}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X)) {F : TopCat.{0}} {s : S}
  (α : F ≅ fiberSpace f s)

abbrev geometricFibreReadout (n : ℕ) : directImageStalk f n s ⟶ B F n :=
  derivedStalkToFiberBetti f I n s ≫ PB α.hom n

def geometricFibreReadoutEquiv (n : ℕ) (h : IsIso (stalkToFiberBetti f s n)) :
    directImageStalk f n s ≃ₗ[ℚ] B F n := by
  let : IsIso (stalkToFiberBetti f s n) := h
  let : IsIso (derivedStalkToFiberBetti f I n s) := by
    unfold derivedStalkToFiberBetti
    infer_instance
  let : IsIso (PB α.hom n) := ((Functor.singularCohomologyFunctor Q n).mapIso α.op).isIso_hom
  exact (asIso (geometricFibreReadout I α n)).toLinearEquiv

theorem geometricFibreReadoutEquiv_apply {n : ℕ} (h : IsIso (stalkToFiberBetti f s n))
    (v : directImageStalk f n s) :
    geometricFibreReadoutEquiv I α n h v = PB α.hom n (derivedStalkToFiberBetti f I n s v) := rfl

variable [LocallyPathConnectedSpace S]

/-- Transport of the native local system, conjugated by the actual
fibre readout. -/
def geometricFibreMonodromy (n : ℕ) (h : IsIso (stalkToFiberBetti f s n))
    (hL : HasLocalGermBasis (R f n)) (γ : Path.Homotopic.Quotient s s) : Module.End ℚ (B F n) :=
  let e := geometricFibreReadoutEquiv I α n h
  (e.symm.trans (((pathTransport (R f n) hL).along γ).trans e)).toLinearMap

theorem geometricFibreMonodromy_fixes_restriction (n : ℕ) (h : ∀ x, IsIso (stalkToFiberBetti f x n))
    (hL : HasLocalGermBasis (R f n)) (γ : Path.Homotopic.Quotient s s) (z : B X n) :
    geometricFibreMonodromy I α n (h s) hL γ (PB (α.hom ≫ fiberInclusion f s) n z) =
      PB (α.hom ≫ fiberInclusion f s) n z := by
  let e := geometricFibreReadoutEquiv I α n (h s)
  let v := totalCohomologyToDerivedStalk f I n s ((totalBettiSheafIso f I n).hom z)
  have hRead : e v = PB (α.hom ≫ fiberInclusion f s) n z := by
    rw [geometricFibreReadoutEquiv_apply]
    have he := ConcreteCategory.congr_hom (totalCohomologyToDerivedStalk_fiber f I n s) z
    change derivedStalkToFiberBetti f I n s v = PB (fiberInclusion f s) n z at he
    rw [he]
    exact (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q α.hom
      (fiberInclusion f s) n) z).symm
  rw [← hRead]
  change e ((pathTransport (R f n) hL).along γ (e.symm (e v))) = e v
  rw [LinearEquiv.symm_apply_apply,
    transport_fixed_of_global_betti f I n hL h (pathTransport (R f n) hL)
      (pathTransport_continuation (R f n) hL) z s γ]

theorem geometricFibreMonodromy_cup {p q : ℕ}
    (hp : IsIso (stalkToFiberBetti f s p)) (hr : IsIso (stalkToFiberBetti f s (p + q)))
    (Lp : HasLocalGermBasis (R f p)) (Lr : HasLocalGermBasis (R f (p + q)))
    (γ : Path.Homotopic.Quotient s s) (z : B X q) (x : B F p) :
    singularCohomologyCup (R := ℚ) F p q (geometricFibreMonodromy I α p hp Lp γ x)
        (PB (α.hom ≫ fiberInclusion f s) q z) =
      geometricFibreMonodromy I α (p + q) hr Lr γ
        (singularCohomologyCup (R := ℚ) F p q x (PB (α.hom ≫ fiberInclusion f s) q z)) := by
  let e := geometricFibreReadoutEquiv I α p hp
  let e' := geometricFibreReadoutEquiv I α (p + q) hr
  let μ := directImageCupGlobalBetti (f := f) (p := p) I z
  let ST := rationalStalkFunctor s
  let τ := pathTransport (R f p) Lp
  let τ' := pathTransport (R f (p + q)) Lr
  have hc (v : directImageStalk f p s) :
      e' (ST.map μ v) = singularCohomologyCup (R := ℚ) F p q (e v)
        (PB (α.hom ≫ fiberInclusion f s) q z) := by
    rw [geometricFibreReadoutEquiv_apply, geometricFibreReadoutEquiv_apply]
    rw [show derivedStalkToFiberBetti f I (p + q) s (ST.map μ v) = _ from
      directImageCupGlobalBetti_fibre I z s v]
    have he := Functor.singularCohomologyPullback_comp Q α.hom (fiberInclusion f s) q
    rw [show PB (α.hom ≫ fiberInclusion f s) q z = PB α.hom q (PB (fiberInclusion f s) q z) from
      ConcreteCategory.congr_hom he z]
    exact singularCohomologyCup_pullback α.hom p q
      (derivedStalkToFiberBetti f I p s v) (PB (fiberInclusion f s) q z)
  have hn := transport_natural_morphism μ Lp Lr τ τ'
    (pathTransport_continuation (R f p) Lp) (pathTransport_continuation (R f (p + q)) Lr)
    γ (e.symm x)
  have hx : e (e.symm x) = x := e.apply_symm_apply x
  change singularCohomologyCup (R := ℚ) F p q (e (τ.along γ (e.symm x)))
      (PB (α.hom ≫ fiberInclusion f s) q z) =
    e' (τ'.along γ (e'.symm (singularCohomologyCup (R := ℚ) F p q x
      (PB (α.hom ≫ fiberInclusion f s) q z))))
  have hcx : singularCohomologyCup (R := ℚ) F p q x
      (PB (α.hom ≫ fiberInclusion f s) q z) = e' (ST.map μ (e.symm x)) := by
    have he := hc (e.symm x)
    rw [hx] at he
    exact he.symm
  rw [← hc, hcx, LinearEquiv.symm_apply_apply]
  exact congrArg e' hn

#print axioms geometricFibreMonodromy_fixes_restriction
#print axioms geometricFibreMonodromy_cup

end

end Mumford.CurveFiberStalk

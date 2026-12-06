import MumfordUpstream.CartesianFibreCharts
import MumfordUpstream.CurveFibreClassContinuation

/-! In a Cartesian family, genuine product charts make the Betti
specializations of a single total-space class into a flat section. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.SimplyConnectedLocalSheaf Mumford.FiberBettiStalk
open MumfordUpstream MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.StratifiedProductFiber
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

local instance cartesianDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)

/-- A topological local product whose homeomorphism preserves the base. -/
def HasBasePreservingProductCharts {X S : TopCat.{0}} (f : X ⟶ S) : Prop :=
  ∀ s : S, ∃ (U : Opens S), s ∈ U ∧ Nonempty (StratifiedProductChart f Set.univ s U)

theorem transport_of_totalFibreClass_of_products
    {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T} {a : Y ⟶ X} {b : T ⟶ S}
    (w : a ≫ f = g ≫ b) (D : CartesianFibreSquare f g a b)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace S]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ)
    (hL : HasLocalGermBasis (R f n)) (τ : LocalSystemPathTransport (R f n))
    (hτ : IsLocalSectionTransport τ) (z : Basic.singularCohomology Q Y n)
    (hChart : HasBasePreservingProductCharts f)
    (hContract : ∀ (t : T) (W : Opens T), t ∈ W → ∃ (V : Opens T) (htV : t ∈ V), V ≤ W ∧
      Nonempty (ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.id V)))
    (hF : ∀ s, IsIso (stalkToFiberBetti f s n))
    {s t : T} (η : Path.Homotopic.Quotient s t)
    (v₀ : directImageStalk f n (b s)) (v₁ : directImageStalk f n (b t))
    (h₀ : PB (fibreBaseChangeMap w s) n (derivedStalkToFiberBetti f I n (b s) v₀) =
      PB (fiberInclusion g s) n z)
    (h₁ : PB (fibreBaseChangeMap w t) n (derivedStalkToFiberBetti f I n (b t) v₁) =
      PB (fiberInclusion g t) n z) :
    τ.along (η.map b.hom) v₀ = v₁ := by
  apply transport_of_totalFibreClass w I n hL τ hτ z _ _ η v₀ v₁ h₀ h₁
  · intro p
    obtain ⟨U,hU,⟨C⟩⟩ := hChart (b p)
    let : IsIso (stalkToFiberBetti g p n) := D.stalkToFibre_isIso C hU n (hContract p)
    exact (ConcreteCategory.bijective_of_isIso (stalkToFiberBetti g p n)).injective
  · intro p
    let : IsIso (stalkToFiberBetti f (b p) n) := hF (b p)
    have hIso : IsIso (PB (fibreBaseChangeMap w p) n) := by
      rw [← D.fibre_hom w p]
      exact ((Functor.singularCohomologyFunctor Q n).mapIso (TopCat.isoOfHomeo (D.fibre p)).op).isIso_hom
    exact (ConcreteCategory.bijective_of_isIso (PB (fibreBaseChangeMap w p) n)).comp
      (ConcreteCategory.bijective_of_isIso (stalkToFiberBetti f (b p) n))

#print axioms transport_of_totalFibreClass_of_products

end

end Mumford.CurveFiberStalk

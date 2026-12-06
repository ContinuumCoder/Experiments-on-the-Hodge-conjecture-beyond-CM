import MumfordUpstream.CurveFibreClassCartesianContinuation

/-! A geometric fibre may be given by a separate homeomorphic
presentation. The two projection equations suffice to identify its
readout with the restrictions in the Cartesian continuation theorem. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.SimplyConnectedLocalSheaf Mumford.FiberBettiStalk
open MumfordUpstream MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

local instance continuationReadoutDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)

variable {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T} {a : Y ⟶ X} {b : T ⟶ S}
  (w : a ≫ f = g ≫ b) (D : CartesianFibreSquare f g a b)

include D in
private theorem fibre_readout_pullback {s : T} {Z : TopCat.{0}}
    (e : Z ≃ₜ fiberSpace f (b s)) (v : Z ⟶ Y)
    (ha : v ≫ a = (TopCat.isoOfHomeo e).hom ≫ fiberInclusion f (b s))
    (hg : ∀ x, g (v x) = s) (n : ℕ) (z : Basic.singularCohomology Q Y n)
    (c : Basic.singularCohomology Q (fiberSpace f (b s)) n)
    (h : PB (TopCat.isoOfHomeo e).hom n c = PB v n z) :
    PB (fibreBaseChangeMap w s) n c = PB (fiberInclusion g s) n z := by
  let e₀ := e.trans (D.fibre s).symm
  let u := (TopCat.isoOfHomeo e₀).hom
  have hu : u ≫ fiberInclusion g s = v := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    let y : Y := fiberInclusion g s (e₀ x)
    change y = v x
    apply D.points.injective
    apply Subtype.ext
    apply Prod.ext
    · rw [D.first, D.first]
      have hh := (D.fibre s).apply_symm_apply (e x)
      change (D.fibre s) (e₀ x) = e x at hh
      exact (congrArg Subtype.val hh).trans (ConcreteCategory.congr_hom ha x).symm
    · rw [D.second, D.second]
      exact (e₀ x).property.trans (hg x).symm
  have hu₀ : u ≫ fibreBaseChangeMap w s = (TopCat.isoOfHomeo e).hom := by
    rw [← D.fibre_hom w s]
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (D.fibre s).apply_symm_apply (e x)
  let : IsIso (PB u n) := ((Functor.singularCohomologyFunctor Q n).mapIso
    (TopCat.isoOfHomeo e₀).op).isIso_hom
  apply (ConcreteCategory.bijective_of_isIso (PB u n)).injective
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp, hu, hu₀]
  exact h

include w D in
theorem transport_of_totalFibreClass_readouts
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace S] (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ)
    (hL : HasLocalGermBasis (R f n)) (τ : LocalSystemPathTransport (R f n))
    (hτ : IsLocalSectionTransport τ) (z : Basic.singularCohomology Q Y n)
    (hChart : HasBasePreservingProductCharts f)
    (hContract : ∀ (t : T) (W : Opens T), t ∈ W → ∃ (V : Opens T) (htV : t ∈ V), V ≤ W ∧
      Nonempty (ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.id V)))
    (hF : ∀ s, IsIso (stalkToFiberBetti f s n))
    {s t : T} (η : Path.Homotopic.Quotient s t)
    {F₀ F₁ : TopCat.{0}} (e₀ : F₀ ≃ₜ fiberSpace f (b s)) (e₁ : F₁ ≃ₜ fiberSpace f (b t))
    (u₀ : F₀ ⟶ Y) (u₁ : F₁ ⟶ Y)
    (ha₀ : u₀ ≫ a = (TopCat.isoOfHomeo e₀).hom ≫ fiberInclusion f (b s))
    (ha₁ : u₁ ≫ a = (TopCat.isoOfHomeo e₁).hom ≫ fiberInclusion f (b t))
    (hg₀ : ∀ x, g (u₀ x) = s) (hg₁ : ∀ x, g (u₁ x) = t)
    (v₀ : directImageStalk f n (b s)) (v₁ : directImageStalk f n (b t))
    (h₀ : PB (TopCat.isoOfHomeo e₀).hom n (derivedStalkToFiberBetti f I n (b s) v₀) = PB u₀ n z)
    (h₁ : PB (TopCat.isoOfHomeo e₁).hom n (derivedStalkToFiberBetti f I n (b t) v₁) = PB u₁ n z) :
    τ.along (η.map b.hom) v₀ = v₁ :=
  transport_of_totalFibreClass_of_products w D I n hL τ hτ z hChart hContract hF η v₀ v₁
    (fibre_readout_pullback w D e₀ u₀ ha₀ hg₀ n z _ h₀)
    (fibre_readout_pullback w D e₁ u₁ ha₁ hg₁ n z _ h₁)

#print axioms transport_of_totalFibreClass_readouts

end
end Mumford.CurveFiberStalk

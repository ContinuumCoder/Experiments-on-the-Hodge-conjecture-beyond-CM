import MumfordUpstream.FibreGermBaseChange
import MumfordUpstream.CurveBettiStalkSheaf
import MumfordUpstream.LocalSystemTransportNaturality

/-! A global Betti class upstairs gives compatible fibre classes along
each path in the changed base. Continuation occurs in the native higher
direct-image sheaf. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory TopologicalSpace
open TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.SimplyConnectedLocalSheaf Mumford.FiberBettiStalk Mumford.EtaleGermTransport
open MumfordUpstream MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.LocalSystemTransportNaturality MumfordUpstream.RationalLocalSystemMonodromy
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

local instance derived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev PB := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev P := @fiberBettiPresheaf
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s
private abbrev R {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)

variable {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T}
  {a : Y ⟶ X} {b : T ⟶ S} (w : a ≫ f = g ≫ b)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace S]

def bettiPresheafToDirectImage (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    P f n ⟶ (R f n).obj :=
  toSheafify (Opens.grothendieckTopology S) (P f n) ≫ (directImageBettiSheafIso f I n).inv.hom

omit [LocallyPathConnectedSpace S] in
theorem bettiPresheafToDirectImage_stalk (I : InjectiveResolution (constantRationalSheaf X))
    (n : ℕ) (s : S) :
    (stalkFunctor Coeff s).map (bettiPresheafToDirectImage (f := f) I n) =
      (directImageBettiStalkIso f I n s).inv := by
  rw [bettiPresheafToDirectImage, Functor.map_comp]
  exact directImageBettiStalk_of_sheafification f I n s

theorem transport_of_totalFibreClass (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ)
    (hL : HasLocalGermBasis (R f n)) (τ : LocalSystemPathTransport (R f n))
    (hτ : IsLocalSectionTransport τ) (z : Basic.singularCohomology Q Y n)
    (hSource : ∀ t, Function.Injective (stalkToFiberBetti g t n))
    (hTarget : ∀ t, Function.Bijective
      (fun u => PB (fibreBaseChangeMap w t) n (stalkToFiberBetti f (b t) n u)))
    {s t : T} (η : Path.Homotopic.Quotient s t)
    (v₀ : directImageStalk f n (b s)) (v₁ : directImageStalk f n (b t))
    (h₀ : PB (fibreBaseChangeMap w s) n (derivedStalkToFiberBetti f I n (b s) v₀) =
      PB (fiberInclusion g s) n z)
    (h₁ : PB (fibreBaseChangeMap w t) n (derivedStalkToFiberBetti f I n (b t) v₁) =
      PB (fiberInclusion g t) n z) :
    τ.along (η.map b.hom) v₀ = v₁ := by
  classical
  let k (t : T) (u : (P f n).stalk (b t)) :=
    PB (fibreBaseChangeMap w t) n (stalkToFiberBetti f (b t) n u)
  let v (t : T) := ((hTarget t).surjective (PB (fiberInclusion g t) n z)).choose
  have hv (t : T) : k t (v t) = PB (fiberInclusion g t) n z :=
    ((hTarget t).surjective (PB (fiberInclusion g t) n z)).choose_spec
  let φ := bettiPresheafToDirectImage (f := f) I n
  let u (t : T) : directImageStalk f n (b t) := (stalkFunctor Coeff (b t)).map φ (v t)
  have hu (t : T) : u t = (directImageBettiStalkIso f I n (b t)).inv (v t) := by
    exact ConcreteCategory.congr_hom (bettiPresheafToDirectImage_stalk I n (b t)) (v t)
  have hu_eq (t : T) (c : directImageStalk f n (b t))
      (hc : PB (fibreBaseChangeMap w t) n (derivedStalkToFiberBetti f I n (b t) c) =
        PB (fiberInclusion g t) n z) : u t = c := by
    apply (ConcreteCategory.bijective_of_isIso (directImageBettiStalkIso f I n (b t)).hom).injective
    apply (hTarget t).injective
    let e := directImageBettiStalkIso f I n (b t)
    have hCancel : e.hom (e.inv (v t)) = v t := ConcreteCategory.congr_hom e.inv_hom_id (v t)
    change k t (e.hom (u t)) = k t (e.hom c)
    rw [hu, hCancel]
    exact (hv t).trans hc.symm
  rw [← hu_eq s v₀ h₀, ← hu_eq t v₁ h₁]
  let native := pathTransport (R f n) hL
  have hSame : τ.along (η.map b.hom) (u s) = native.along (η.map b.hom) (u s) := by
    have h := transport_natural_morphism (𝟙 (R f n)) hL hL τ native hτ
      (pathTransport_continuation (R f n) hL) (η.map b.hom) (u s)
    change (ST (b t)).map (𝟙 (R f n)) (τ.along (η.map b.hom) (u s)) =
      native.along (η.map b.hom) ((ST (b s)).map (𝟙 (R f n)) (u s)) at h
    rw [(ST (b t)).map_id, (ST (b s)).map_id] at h
    exact h
  rw [hSame]
  obtain ⟨p⟩ := η
  let lift : C(unitInterval,EtaleSpace (R f n).obj) :=
    ⟨fun r => etaleMap φ ⟨b (p r),v (p r)⟩,
      (continuous_etaleMap φ).comp
        ((continuous_fibreGerms_of_totalClass w n z hSource
          (fun t => (hTarget t).injective) v hv).comp p.continuous)⟩
  have hl₀ : lift 0 = ⟨b s,u s⟩ := by
    change etaleMap φ ⟨b (p 0),v (p 0)⟩ = _
    rw [p.source]
    rfl
  have hl₁ : lift 1 = ⟨b t,u t⟩ := by
    change etaleMap φ ⟨b (p 1),v (p 1)⟩ = _
    rw [p.target]
    rfl
  exact pathTransport_eq_of_continuous_germ_lift (R f n) hL
    (p.map b.hom.continuous) lift rfl (u s) (u t) hl₀ hl₁

#print axioms transport_of_totalFibreClass

end

end Mumford.CurveFiberStalk

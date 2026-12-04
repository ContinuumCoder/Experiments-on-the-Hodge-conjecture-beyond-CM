import MumfordUpstream.RationalDerivedGlobalCochainPullback
import MumfordUpstream.CurveFiberStalk

/-! The naturality of ordinary singular Betti cohomology and the
chosen global rational sheaf comparison for open embeddings. -/

namespace MumfordUpstream.RationalOrdinaryBettiPullback

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveFiberStalk
open Mumford.RationalOpenCochainComparison
open MumfordUpstream.RationalOpenCochainPullback MumfordUpstream.RationalDerivedGlobalCochainPullback
open MumfordUpstream.RationalResolutionDerivedGlobal MumfordUpstream.CurveBettiGlobalComparison
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev Γ := rationalGlobalSections
private abbrev G (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)
private abbrev C (X : TopCat.{0}) := RationalSheaves X

local instance derivedSheaves (X : TopCat.{0}) : HasDerivedCategory (C X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _
local instance (X : TopCat.{0}) : (G X).Additive where map_add := rfl

private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor R (n : ℤ)
private abbrev Ξ (n : ℕ) (L : CochainComplex.Plus R) :=
  (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app L.obj

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

private theorem globalCohomologyPullback_model (hf : Topology.IsOpenEmbedding f) (n : ℕ) :
    homologyMap (globalCochainPullback f I J).hom (n : ℤ) ≫ (resolutionIntegerCohomologyIso I n).hom =
      (resolutionIntegerCohomologyIso J n).hom ≫ restrictCohomology f hf (n : ℤ) := by
  let F := H n
  let u := globalCochainPullback f I J
  let LX := (Γ X).mapCochainComplexPlus.obj (injectiveResolutionPlus I)
  let LY := (Γ Y).mapCochainComplexPlus.obj (injectiveResolutionPlus J)
  have h := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality u.hom
  change F.map (Qm.map u) ≫ (Ξ n LX).hom = (Ξ n LY).hom ≫ homologyMap u.hom (n : ℤ) at h
  change homologyMap u.hom (n : ℤ) ≫ (Ξ n LX).inv ≫ F.map (resolutionDerivedGlobalIso I).hom =
    ((Ξ n LY).inv ≫ F.map (resolutionDerivedGlobalIso J).hom) ≫ F.map (rationalSectionsRestriction f hf)
  apply (cancel_epi (Ξ n LY).hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h,Iso.hom_inv_id_assoc,← F.map_comp,globalCochainPullback_model,F.map_comp]

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]

/-- The exact global Betti comparison used to define the Leray edge is
natural for the original open inclusions. The same statement applies to
homeomorphisms such as the covering involution. -/
theorem totalBettiSheafIso_pullback {B B' : TopCat.{0}} (k : Y ⟶ B) (l : X ⟶ B')
    (hf : Topology.IsOpenEmbedding f) (n : ℕ) :
    (totalBettiSheafIso k J n).hom ≫ restrictCohomology f hf (n : ℤ) =
      Functor.singularCohomologyPullback Q f n ≫ (totalBettiSheafIso l I n).hom := by
  let u := globalCochainPullback f I J
  let v := ((G Y).mapHomologicalComplex (.up ℕ)).map (injectiveCochainPullback f I J)
  let LX := rationalSheafSectionsComplex (⊤ : Opens X) I.cocomplex
  let LY := rationalSheafSectionsComplex (⊤ : Opens Y) J.cocomplex
  let p := inverseImageOpenMap f (⊤ : Opens Y)
  let hX := LX.extendHomologyIso E (rfl : E.f n = (n : ℤ))
  let hY := LY.extendHomologyIso E (rfl : E.f n = (n : ℤ))
  let eX := sectionsExtendIso I.cocomplex
  let eY := sectionsExtendIso J.cocomplex
  let qX := (singularCohomologyPresheafTopIso Q X n).inv
  let qY := (singularCohomologyPresheafTopIso Q Y n).inv
  let cX := homologyMap (openToInjective I (⊤ : Opens X)) n
  let cY := homologyMap (openToInjective J (⊤ : Opens Y)) n
  let zX := (CochainComplex.Plus.ι R).mapIso eX
  let zY := (CochainComplex.Plus.ι R).mapIso eY
  have hu := congrArg (fun z => (CochainComplex.Plus.ι R).map z) (globalCochainPullback_top f I J)
  have hu' : u.hom ≫ zX.hom = zY.hom ≫ extendMap v E := by
    simp only [Functor.map_comp] at hu
    exact hu
  have h₀ : eY.inv.hom ≫ u.hom = extendMap v E ≫ eX.inv.hom := by
    change zY.inv ≫ u.hom = extendMap v E ≫ zX.inv
    apply (cancel_mono zX.hom).mp
    rw [Category.assoc,hu',zY.inv_hom_id_assoc,Category.assoc,zX.inv_hom_id]
    exact (Category.comp_id _).symm
  have h₁ : hY.inv ≫ homologyMap (extendMap v E) (n : ℤ) = homologyMap v n ≫ hX.inv := by
    apply (cancel_mono hX.hom).mp
    have hn : homologyMap (extendMap v E) (n : ℤ) ≫ hX.hom = hY.hom ≫ homologyMap v n :=
      extendHomologyIso_hom_naturality v E (rfl : E.f n = (n : ℤ))
    rw [Category.assoc,hn,hY.inv_hom_id_assoc,Category.assoc,hX.inv_hom_id]
    exact (Category.comp_id _).symm
  have h₂ : cY ≫ homologyMap v n = Functor.singularCohomologyPullback Q p n ≫ cX :=
    (openToInjective_pullback f I J ⊤ n).symm
  have h₃ : qY ≫ Functor.singularCohomologyPullback Q p n = Functor.singularCohomologyPullback Q f n ≫ qX := by
    change Functor.singularCohomologyPullback Q (Opens.inclusionTopIso Y).hom n ≫
      Functor.singularCohomologyPullback Q p n =
      Functor.singularCohomologyPullback Q f n ≫ Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
    rfl
  rw [totalBettiSheafIso_normalized_top,totalBettiSheafIso_normalized_top]
  change (qY ≫ cY ≫ hY.inv ≫ homologyMap eY.inv.hom (n : ℤ) ≫
      (resolutionIntegerCohomologyIso J n).hom) ≫ restrictCohomology f hf (n : ℤ) =
    Functor.singularCohomologyPullback Q f n ≫ qX ≫ cX ≫ hX.inv ≫
      homologyMap eX.inv.hom (n : ℤ) ≫ (resolutionIntegerCohomologyIso I n).hom
  simp only [Category.assoc]
  rw [← globalCohomologyPullback_model f I J hf n,← homologyMap_comp_assoc,h₀,homologyMap_comp_assoc,
    reassoc_of% h₁,reassoc_of% h₂, reassoc_of% h₃]

#print axioms totalBettiSheafIso_pullback

end
end MumfordUpstream.RationalOrdinaryBettiPullback

import MumfordUpstream.RationalFiniteCochainTransfer

/-! Rational Betti pullback along a closed finite map with a
nonzero scalar trace is injective, also across its ramification. -/

namespace MumfordUpstream.RationalFiniteCochainTransfer

open CategoryTheory TopologicalSpace
open Mumford.CurveConstantExtension Mumford.FiniteDirectImage
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.RationalFlasqueResolutionCohomology
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

private def ontoWhole {X : TopCat.{0}} (V : Opens X) (hV : ∀ x : X, x ∈ V) :
    TopCat.of V ≅ X where
  hom := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  inv := TopCat.ofHom ⟨fun x => ⟨x, hV x⟩, continuous_id.subtype_mk _⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

private theorem pull_id (X : TopCat.{0}) (n : ℕ) (a : H X n) : pull (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q X n) a

theorem inverseImageOpen_pullback_injective_of_trace {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (tr : (rationalSheafPushforward f).obj (LC X) ⟶ LC Y)
    (d : ℕ) (hd : d ≠ 0) (htr : lcRestriction f ≫ tr = d • 𝟙 (LC Y))
    (V : Opens Y) (n : ℕ) :
    Function.Injective (pull (inverseImageOpenMap f V) n) := by
  let E := finiteCochainIso f hf hfin V n
  let F := openCochainIso Y V n
  let H := resolutionCohomology V n
  have hsplit : H.map (lcRestriction f) ≫ H.map tr = d • 𝟙 _ := by
    rw [← Functor.map_comp, htr, Functor.map_nsmul]
    exact congrArg (fun k => d • k) (H.map_id (LC Y))
  intro a b hab
  have he := ConcreteCategory.congr_hom (finiteCochainIso_pullback f hf hfin V n) a
  have he' := ConcreteCategory.congr_hom (finiteCochainIso_pullback f hf hfin V n) b
  change E.hom (pull (inverseImageOpenMap f V) n a) = H.map (lcRestriction f) (F.hom a) at he
  change E.hom (pull (inverseImageOpenMap f V) n b) = H.map (lcRestriction f) (F.hom b) at he'
  rw [hab, he'] at he
  have h : (H.map (lcRestriction f) ≫ H.map tr) (F.hom b) =
      (H.map (lcRestriction f) ≫ H.map tr) (F.hom a) :=
    congrArg (H.map tr) he
  rw [hsplit] at h
  change d • (F.hom b) = d • (F.hom a) at h
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hQ : (d : ℚ) • F.hom b = (d : ℚ) • F.hom a := by
    simpa only [Nat.cast_smul_eq_nsmul] using h
  have hF := congrArg (fun x : H.obj (LC Y) => (d : ℚ)⁻¹ • x) hQ
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hdQ, one_smul, one_smul] at hF
  exact ((ModuleCat.mono_iff_injective F.hom).mp inferInstance hF).symm

theorem singular_pullback_injective_of_trace {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (tr : (rationalSheafPushforward f).obj (LC X) ⟶ LC Y)
    (d : ℕ) (hd : d ≠ 0) (htr : lcRestriction f ≫ tr = d • 𝟙 (LC Y)) (n : ℕ) :
    Function.Injective (pull f n) := by
  let V : Opens Y := ⊤
  let e := ontoWhole ((Opens.map f).obj V) (fun _ => trivial)
  let e' := ontoWhole V (fun _ => trivial)
  let t := inverseImageOpenMap f V
  have hq : t ≫ e'.hom = e.hom ≫ f := rfl
  intro a b hab
  have ht : pull t n (pull e'.hom n a) = pull t n (pull e'.hom n b) := by
    rw [pull_comp t e'.hom n a, pull_comp t e'.hom n b, hq,
      ← pull_comp e.hom f n a, ← pull_comp e.hom f n b, hab]
  have hh := inverseImageOpen_pullback_injective_of_trace f hf hfin tr d hd htr V n ht
  have h := congrArg (pull e'.inv n) hh
  rwa [pull_comp e'.inv e'.hom, pull_comp e'.inv e'.hom, e'.inv_hom_id, pull_id, pull_id] at h

#print axioms singular_pullback_injective_of_trace

end
end MumfordUpstream.RationalFiniteCochainTransfer

import MumfordUpstream.SupportedSingularSheafDeck

/-! # Comparing inverse-image and closed-support normalizations of geometric pullback -/

namespace MumfordUpstream.RelativeOpenPullbackCast

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.SupportedSingularCohomologySheaf
open MumfordUpstream.SupportedSingularSheafDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev R {X : TopCat.{0}} (V : Opens X) (n : ℕ) :=
  relativeCohomologyPresheaf Q X (V : Set X) n
private abbrev L {X : TopCat.{0}} (V : Opens X) (n : ℕ) := relativeOpenCohomologySheaf X V n

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y)

private abbrev O' := (Opens.map f).obj O

/-- The relative presheaf pullback with the target expressed using an equal
open complement is the pullback of the same map of pairs. -/
theorem relativeOpenPresheafPullback_cast (V : Opens X) (hV : O' f O = V) (n : ℕ) (W : Opens Y) :
    (relativeOpenPresheafPullback f O n).app (op W) ≫
      (eqToHom (congrArg (fun U => R U n) hV)).app (op ((Opens.map f).obj W)) =
    relativeSingularCohomologyMap Q (inverseImageOpenMap f W)
      (show MapsTo _ (relativeOpenSubspace (V : Set X) ((Opens.map f).obj W))
        (relativeOpenSubspace (O : Set Y) W) from fun x hx =>
          (show x.val ∈ O' f O from (congrArg (fun H : Opens X => x.val ∈ H) hV).mpr hx)) n := by
  subst V
  simp only [eqToHom_refl]
  rfl

/-- The inverse-image-open pullback and the closed-support pullback agree after
transport along the defining equality of open complements. -/
theorem relativeSupportSheafPullback_eq_open {S : Set X} {T : Set Y} (hS : IsClosed S) (hT : IsClosed T)
    (h : O' f (⟨Tᶜ, hT.isOpen_compl⟩ : Opens Y) = (⟨Sᶜ, hS.isOpen_compl⟩ : Opens X))
    (hf : MapsTo f Sᶜ Tᶜ) (n : ℕ) :
    relativeSupportSheafPullback f S T hf n =
      relativeOpenSheafPullback f ⟨Tᶜ, hT.isOpen_compl⟩ n ≫
        (TopCat.Sheaf.pushforward C f).map (eqToHom (congrArg (fun U => L U n) h)) := by
  have hs : S = f ⁻¹' T := by
    apply compl_injective
    exact (congrArg (fun U : Opens X => (U : Set X)) h).symm
  subst S
  have ho : O' f (⟨Tᶜ, hT.isOpen_compl⟩ : Opens Y) =
      (⟨(f ⁻¹' T)ᶜ, hS.isOpen_compl⟩ : Opens X) := rfl
  have hh : h = ho := Subsingleton.elim _ _
  rw [hh]
  let P := TopCat.Sheaf.pushforward C f
  let A := L (O' f (⟨Tᶜ, hT.isOpen_compl⟩ : Opens Y)) n
  let a := relativeOpenSheafPullback f ⟨Tᶜ, hT.isOpen_compl⟩ n
  change relativeSupportSheafPullback f (f ⁻¹' T) T hf n =
    a ≫ P.map (𝟙 A)
  calc
    _ = a := rfl
    _ = a ≫ 𝟙 (P.obj A) := (Category.comp_id a).symm
    _ = _ := congrArg (a ≫ ·) (P.map_id A).symm

#print axioms relativeSupportSheafPullback_eq_open

end

end MumfordUpstream.RelativeOpenPullbackCast

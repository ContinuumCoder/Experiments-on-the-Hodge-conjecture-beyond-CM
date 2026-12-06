import MumfordUpstream.CubicToricHigherDirectImage
import MumfordUpstream.DerivedSectionsLowDegrees
import MumfordUpstream.RationalTopologicalDirectImage

/-! Low-degree sections of the actual zero-pole coefficient modules
on the Newton modification, via their underived images on the base. -/

namespace MumfordUpstream.CubicToricDirectImageSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.Cubic.Toric Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicToricHigherDirectImage MumfordUpstream.DerivedSectionsLowDegrees
open MumfordUpstream.ShiftedDerivedSingleCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf Ab X
private abbrev Γ₀ (X : TopCat.{0}) : Sh X ⥤ Ab := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev I {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pullback Ab f
private abbrev stalk {X : TopCat.{0}} (x : X) :=
  TopCat.Sheaf.forget Ab X ⋙ TopCat.Presheaf.stalkFunctor Ab x

local instance (X : TopCat.{0}) : HasDerivedCategory.{1} (Sh X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := by intros; rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : PreservesFiniteLimits (P f) := by
  let : (P f).IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f).isRightAdjoint
  infer_instance
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (I f).Additive :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f).left_adjoint_additive

private def stalkPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    stalk (f x) ≅ I f ⋙ stalk x := by
  let F := TopCat.Presheaf.pullback Ab f
  let G := TopCat.Presheaf.stalkFunctor Ab x
  let K := Opens.grothendieckTopology X
  let a := TopCat.Sheaf.pullbackIso Ab f
  let e : stalk (f x) ≅ TopCat.Sheaf.forget Ab Y ⋙ F ⋙ G :=
    NatIso.ofComponents (fun A => TopCat.Presheaf.stalkPullbackIso Ab f A.presheaf x) (fun {_ _} u =>
      OAI.AlgebraicGeometry.SheafCohomology.ClosedImmersion.ProjectiveVanishing.TopCat.stalkPullbackHom_naturality f u.hom x)
  let η : G ≅ presheafToSheaf K Ab ⋙ stalk x :=
    NatIso.ofComponents (fun A => @asIso _ _ _ _ (G.map (toSheafify K A))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) x Ab A)) (fun {A B} u => by
      change G.map u ≫ G.map (toSheafify K B) = G.map (toSheafify K A) ≫ G.map (sheafifyMap K u)
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (toSheafify_naturality K u))
  exact e ≪≫ Functor.isoWhiskerLeft (TopCat.Sheaf.forget Ab Y) (Functor.isoWhiskerLeft F η) ≪≫
    Functor.isoWhiskerRight a.symm (stalk x)

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects := by
  have hexact : ∀ S : ShortComplex (Sh Y), S.Exact → (S.map (I f)).Exact := by
    intro S hS
    apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    intro x
    exact (ShortComplex.exact_iff_of_iso (S.mapNatIso (stalkPullback f x))).mp
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hS (f x))
  have hPreserves : PreservesFiniteLimits (I f) ∧ PreservesFiniteColimits (I f) :=
    ((I f).exact_tfae.out 2 4).mp hexact
  let : PreservesFiniteLimits (I f) := hPreserves.1
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f)

private def sectionsPushforward {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P f ⋙ Γ₀ Y ≅ Γ₀ X := by
  let eX := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab
    (isTerminalTop : IsTerminal (⊤ : Opens X))
  let eY := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology Y) Ab
    (isTerminalTop : IsTerminal (⊤ : Opens Y))
  exact Functor.isoWhiskerLeft (P f) eY ≪≫ Iso.refl _ ≪≫ eX.symm

private abbrev X : TopCat.{0} := witnessNewtonScheme
private abbrev Y : TopCat.{0} := ambientNewtonSpace
private abbrev f := witnessNewtonToAmbient.base

/-- Up through degree two the sections of each original coefficient
sheaf on the Newton modification are computed by the underived image
on the affine base. -/
def witnessZeroPole_sectionsIso (k : Fin 6) (n : ℕ) (hn : n ≤ 2) :
    ((Γ₀ X).rightDerived n).obj (coefficientSheaf k) ≅
      ((Γ₀ Y).rightDerived n).obj (pushforward.obj (coefficientSheaf k)) := by
  let C : Sh X := coefficientSheaf k
  let F : Sh X ⥤ Sh Y := pushforward
  let G := Γ₀ Y
  have h (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : IsZero ((F.rightDerived i).obj C) := by
    have hb : i ≤ 2 := hin.trans hn
    interval_cases i
    · exact witnessZeroPole_higherDirectImage_one_zero k
    · exact witnessZeroPole_higherDirectImage_two_zero k
  let K := (DerivedCategory.Plus.singleFunctor (Sh X) 0).obj C
  let H := DerivedCategory.Plus.homologyFunctor Ab n
  let e₁ : H.obj ((Γ₀ X).rightDerivedFunctorPlus.obj K) ≅ ((Γ₀ X).rightDerived n).obj C := by
    simpa only [zero_add,H,K] using shiftedSingleDerivedCohomologyIso (Γ₀ X) C 0 n
  let e₂ : H.obj ((F ⋙ G).rightDerivedFunctorPlus.obj K) ≅ ((F ⋙ G).rightDerived n).obj C := by
    simpa only [zero_add,H,K] using shiftedSingleDerivedCohomologyIso (F ⋙ G) C 0 n
  exact e₁.symm ≪≫ H.mapIso ((rightDerivedNatIso (sectionsPushforward f)).symm.app K) ≪≫
    e₂ ≪≫ lowDegreeRightDerivedCompositionIso F G C n h

#print axioms witnessZeroPole_sectionsIso

end
end MumfordUpstream.CubicToricDirectImageSections

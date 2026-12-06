import MumfordUpstream.DerivedSectionsLowDegrees
import MumfordUpstream.LocalHigherDirectImage
import OAI.AlgebraicGeometry.SheafCohomology.ClosedImmersion
import OAI.AlgebraicGeometry.SheafCohomology.Cech.DerivedGlobalSections

/-! Low-degree Leray comparison for the underlying Zariski sheaves. -/

namespace MumfordUpstream.ZariskiLowDegreeLeray

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology
open MumfordUpstream.DerivedSectionsLowDegrees

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf Ab X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab

local instance : PreservesFilteredColimitsOfSize.{0,0} (forget Ab) :=
  preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Ab :=
  HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory.{1} (Sh X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

private def stalk (X : TopCat.{0}) (x : X) : Sh X ⥤ Ab :=
  TopCat.Sheaf.forget Ab X ⋙ TopCat.Presheaf.stalkFunctor Ab x

local instance (X : TopCat.{0}) (x : X) : (stalk X x).Additive := by
  unfold stalk
  infer_instance

private def stalkPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    stalk Y (f x) ≅ TopCat.Sheaf.pullback Ab f ⋙ stalk X x := by
  let F := TopCat.Presheaf.pullback Ab f
  let G := TopCat.Presheaf.stalkFunctor Ab x
  let J := Opens.grothendieckTopology X
  let a := TopCat.Sheaf.pullbackIso Ab f
  let e : stalk Y (f x) ≅ TopCat.Sheaf.forget Ab Y ⋙ F ⋙ G :=
    NatIso.ofComponents (fun A => TopCat.Presheaf.stalkPullbackIso Ab f A.presheaf x)
      (fun {_ _} u => OAI.AlgebraicGeometry.SheafCohomology.ClosedImmersion.ProjectiveVanishing.TopCat.stalkPullbackHom_naturality f u.hom x)
  let η : G ≅ presheafToSheaf J Ab ⋙ stalk X x :=
    NatIso.ofComponents (fun A => @asIso _ _ _ _ (G.map (toSheafify J A))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := X) x Ab A)) (fun {_ _} u => by
      change G.map u ≫ G.map (toSheafify J _) = G.map (toSheafify J _) ≫ G.map (sheafifyMap J u)
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (toSheafify_naturality J u))
  exact e ≪≫ Functor.isoWhiskerLeft (TopCat.Sheaf.forget Ab Y) (Functor.isoWhiskerLeft F η) ≪≫
    Functor.isoWhiskerRight a.symm (stalk X x)

private theorem pullback_preservesFiniteLimits {X Y : TopCat.{0}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback Ab f) := by
  let F := TopCat.Sheaf.pullback Ab f
  let : F.Additive := (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f).left_adjoint_additive
  have e := F.exact_tfae.out 2 4
  refine (e.mp ?_).1
  intro S hS
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  exact (ShortComplex.exact_iff_of_iso (S.mapNatIso (stalkPullbackIso f x))).mp
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hS (f x))

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects := by
  let : PreservesFiniteLimits (TopCat.Sheaf.pullback Ab f) := pullback_preservesFiniteLimits f
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f)

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : PreservesFiniteLimits (P f) := by
  let : (P f).IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction Ab f).isRightAdjoint
  infer_instance

private def globalSections_topIso (X : TopCat.{0}) :
    Γ₀ X ≅ (sheafSections (Opens.grothendieckTopology X) Ab).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens X))

private def pushforwardGlobalSectionsIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P f ⋙ Γ₀ Y ≅ Γ₀ X :=
  Functor.isoWhiskerLeft _ (globalSections_topIso Y) ≪≫ Iso.refl _ ≪≫ (globalSections_topIso X).symm

theorem sheafPushforward_preservesInjectiveObjects {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := inferInstance

def sheafPushforwardGlobalSectionsIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P f ⋙ Γ₀ Y ≅ Γ₀ X := pushforwardGlobalSectionsIso f

/-- Vanishing of the first `n` higher direct images gives the ordinary
direct-image calculation of degree `n` cohomology. -/
def lowDegreePushforwardCohomologyIso {X Y : TopCat.{0}} (f : X ⟶ Y) (N : Sh X) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → IsZero (((P f).rightDerived k).obj N)) :
    ((Γ₀ X).rightDerived n).obj N ≅ ((Γ₀ Y).rightDerived n).obj ((P f).obj N) := by
  let I := injectiveResolution N
  let : (Γ₀ X).Additive := (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
  let : (Γ₀ Y).Additive := (constantSheafΓAdj (Opens.grothendieckTopology Y) Ab).right_adjoint_additive
  let F := P f ⋙ Γ₀ Y
  let : F.Additive := inferInstanceAs ((P f ⋙ Γ₀ Y).Additive)
  let e := pushforwardGlobalSectionsIso f
  let J : (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ≅
      ((Γ₀ X).mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
    HomologicalComplex.Hom.isoOfComponents (fun i => e.app (I.cocomplex.X i))
      (fun i j _ => (e.hom.naturality (I.cocomplex.d i j)).symm)
  exact I.isoRightDerivedObj (Γ₀ X) n ≪≫
    (HomologicalComplex.homologyFunctor Ab (.up ℕ) n).mapIso J.symm ≪≫
    (I.isoRightDerivedObj F n).symm ≪≫
    lowDegreeRightDerivedCompositionIso (P f) (Γ₀ Y) N n h

theorem isZero_schemeCohomology_of_pushforward {X Y : Scheme.{0}} (f : X ⟶ Y)
    (N : X.Modules) (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → IsZero (((P f.base).rightDerived k).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)))
    (hY : IsZero ((Sheaf.functorH (Opens.grothendieckTopology Y) n).obj
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj N)))) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) n).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)) := by
  let A := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  let B := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj N)
  let eX : (Sheaf.functorH (Opens.grothendieckTopology X) n).obj A ≅ ((Γ₀ X.toTopCat).rightDerived n).obj A :=
    (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections (X := X.toTopCat) A n).toAddCommGrpIso
  let eY : (Sheaf.functorH (Opens.grothendieckTopology Y) n).obj B ≅ ((Γ₀ Y.toTopCat).rightDerived n).obj B :=
    (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections (X := Y.toTopCat) B n).toAddCommGrpIso
  exact hY.of_iso (eX ≪≫ lowDegreePushforwardCohomologyIso f.base A n h ≪≫ eY.symm)

#print axioms isZero_schemeCohomology_of_pushforward

end
end MumfordUpstream.ZariskiLowDegreeLeray

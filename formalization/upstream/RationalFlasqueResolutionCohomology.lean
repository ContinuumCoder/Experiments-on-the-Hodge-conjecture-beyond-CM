import MumfordUpstream.ResolutionComparisonHomotopy
import MumfordUpstream.RationalOpenCochainComparison

/-! Cohomology from actual flasque resolutions and compatibility with a
map of their augmented cochain complexes. -/

namespace MumfordUpstream.RationalFlasqueResolutionCohomology

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.RationalOpenCochainComparison
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open MumfordUpstream.ResolutionComparisonHomotopy

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev C := ModuleCat.{0} ℚ
private abbrev S (X : TopCat.{0}) := TopCat.Sheaf C X

private def desc_add {D : Type*} [Category* D] [Abelian D]
    {A B : D} (I : InjectiveResolution A) (J : InjectiveResolution B) (f g : A ⟶ B) :
    Homotopy (InjectiveResolution.desc (f + g) J I)
      (InjectiveResolution.desc f J I + InjectiveResolution.desc g J I) := by
  apply InjectiveResolution.descHomotopy (f + g)
  · exact InjectiveResolution.desc_commutes _ _ _
  · rw [Preadditive.comp_add, InjectiveResolution.desc_commutes,
      InjectiveResolution.desc_commutes, Functor.map_add, Preadditive.add_comp]

local instance sections_additive {X : TopCat.{0}} (U : Opens X) :
    (rationalSheafSections U).Additive := by
  infer_instance

/-- Sheaf cohomology on an open, computed by injective resolutions. -/
def resolutionCohomology {X : TopCat.{0}} (U : Opens X) (n : ℕ) : S X ⥤ C where
  obj A := (rationalSheafSectionsComplex U (injectiveResolution A).cocomplex).homology n
  map f := homologyMap (((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map
    (InjectiveResolution.desc f _ _)) n
  map_id A := by
    let G := (rationalSheafSections U).mapHomologicalComplex (.up ℕ)
    have h := ((rationalSheafSections U).mapHomotopy
      (InjectiveResolution.descIdHomotopy A (injectiveResolution A))).homologyMap_eq n
    change _ = homologyMap (G.map (𝟙 (injectiveResolution A).cocomplex)) n at h
    rw [G.map_id, homologyMap_id] at h
    exact h
  map_comp f g := by
    have h := ((rationalSheafSections U).mapHomotopy
      (InjectiveResolution.descCompHomotopy f g (injectiveResolution _) (injectiveResolution _)
        (injectiveResolution _))).homologyMap_eq n
    simpa only [Functor.map_comp, homologyMap_comp] using h

instance {X : TopCat.{0}} (U : Opens X) (n : ℕ) : (resolutionCohomology U n).Additive where
  map_add {A B} f g := by
    have h := ((rationalSheafSections U).mapHomotopy
      (desc_add (injectiveResolution _) (injectiveResolution _) f g)).homologyMap_eq n
    simpa only [resolutionCohomology, Functor.map_add, homologyMap_add] using h

/-- A termwise flasque resolution computes ordinary sheaf cohomology on
each open with the specified augmentation. -/
def flasqueSectionsIso {X : TopCat.{0}} {A : S X} (K : Data A) (U : Opens X)
    (hK : ∀ n, TopCat.Sheaf.IsFlasque (K.complex.X n)) (n : ℕ) :
    (rationalSheafSectionsComplex U K.complex).homology n ≅ (resolutionCohomology U n).obj A := by
  let I := injectiveResolution A
  let f := toInjective K I
  have : QuasiIso f := toInjective_quasiIso K I
  let G := (rationalSheafSections U).mapHomologicalComplex (.up ℕ)
  have h := natSections_quasiIso f hK (fun n => by have := I.injective n; exact injective_isFlasque _) U
  exact isoOfQuasiIsoAt (G.map f) n

theorem toInjective_comp_augmentation {D : Type*} [Category* D] [Abelian D] {A : D}
    (K : Data A) (J : InjectiveResolution A) :
    K.augmentation ≫ (toInjective K J).f 0 = J.ι.f 0 :=
  augmentation_zeroMap K J

/-- The comparison is natural for actual cochain maps respecting the
augmentations. -/
theorem flasqueSectionsIso_naturality {X : TopCat.{0}} {A B : S X} (K : Data A) (L : Data B)
    (u : A ⟶ B) (f : K.complex ⟶ L.complex)
    (hf : K.augmentation ≫ f.f 0 = u ≫ L.augmentation) (U : Opens X)
    (hK : ∀ n, TopCat.Sheaf.IsFlasque (K.complex.X n))
    (hL : ∀ n, TopCat.Sheaf.IsFlasque (L.complex.X n)) (n : ℕ) :
    homologyMap (((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map f) n ≫
        (flasqueSectionsIso L U hL n).hom =
      (flasqueSectionsIso K U hK n).hom ≫ (resolutionCohomology U n).map u := by
  let I := injectiveResolution A
  let J := injectiveResolution B
  let g := toInjective K I
  let g' := toInjective L J
  let d := InjectiveResolution.desc u J I
  let F := rationalSheafSections U
  let G := F.mapHomologicalComplex (.up ℕ)
  have h : Homotopy (f ≫ g') (g ≫ d) := comparisonHomotopy (J := J) _ _ (by
    change K.augmentation ≫ (f.f 0 ≫ g'.f 0) = K.augmentation ≫ (g.f 0 ≫ d.f 0)
    rw [← Category.assoc, ← Category.assoc, hf, Category.assoc u,
      toInjective_comp_augmentation L J, toInjective_comp_augmentation K I]
    exact (InjectiveResolution.desc_commutes_zero u J I).symm)
  change homologyMap (G.map f) n ≫ homologyMap (G.map g') n =
    homologyMap (G.map g) n ≫ homologyMap (G.map d) n
  rw [← homologyMap_comp, ← homologyMap_comp, ← G.map_comp, ← G.map_comp]
  exact (F.mapHomotopy h).homologyMap_eq n

#print axioms flasqueSectionsIso
#print axioms flasqueSectionsIso_naturality

end

end MumfordUpstream.RationalFlasqueResolutionCohomology

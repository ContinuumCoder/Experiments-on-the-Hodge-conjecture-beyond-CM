import MumfordUpstream.RelativeCochainPresheafPullback

/-! Relative cochains on a punctured ambient open can be computed
either on its intersections with ambient opens or on the open itself. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace Opposite HomologicalComplex Set
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}

/-- Intersect an ambient open with the specified larger open for the pair. -/
def intersectionOpenFunctor {X : TopCat.{0}} (V : Opens X) : Opens X ⥤ Opens X where
  obj W := W ⊓ V
  map f := homOfLE (inf_le_inf_right _ (leOfHom f))

variable {X : TopCat.{0}} (V O : Opens X)

private abbrev Y := TopCat.of V
private abbrev f : Y V ⟶ X := V.inclusion'
private abbrev P := Opens.map (f V)

private def intersectionHomeo (W : Opens X) : (P V).obj W ≃ₜ (W ⊓ V : Opens X) where
  toFun p := ⟨p.val.val, p.property, p.val.property⟩
  invFun p := ⟨⟨p.val,p.property.2⟩,p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private abbrev A (W : Opens X) := relativeOpenSubspace (O : Set X) (W ⊓ V : Opens X)
private abbrev B (W : Opens X) := relativeOpenSubspace ((P V).obj O : Set (Y V)) ((P V).obj W)
private abbrev e (W : Opens X) : TopCat.of ((P V).obj W) ≅ TopCat.of (W ⊓ V : Opens X) :=
  TopCat.isoOfHomeo (intersectionHomeo V W)

def relativeCochainIso (K : Type) [Field K] (W : Opens X) :
    relativeSingularCochains (ModuleCat.of K K) (TopCat.of (W ⊓ V : Opens X)) (A V O W) ≅
      relativeSingularCochains (ModuleCat.of K K) (TopCat.of ((P V).obj W)) (B V O W) := by
  let M := ModuleCat.of K K
  let g := e V W
  let hg : MapsTo g.hom (B V O W) (A V O W) := fun _ hx => hx
  let hgi : MapsTo g.inv (A V O W) (B V O W) := fun _ hx => hx
  exact ⟨relativeSingularCochainsMap M g.hom hg,relativeSingularCochainsMap M g.inv hgi,
    relativeSingularCochainsMap_comp_eq_id M g.inv g.hom hgi hg g.inv_hom_id,
    relativeSingularCochainsMap_comp_eq_id M g.hom g.inv hg hgi g.hom_inv_id⟩

private theorem relativeCochainIso_naturality (K : Type) [Field K] {U W : Opens X} (j : U ⟶ W) :
    (relativeCochainPresheaf (ModuleCat.of K K) X (O : Set X)).map ((intersectionOpenFunctor V).map j).op ≫
      (relativeCochainIso V O K U).hom =
    (relativeCochainIso V O K W).hom ≫
      (relativeCochainPresheaf (ModuleCat.of K K) (Y V) ((P V).obj O : Set (Y V))).map ((P V).map j).op := by
  let M := ModuleCat.of K K
  let f := (Opens.toTopCat X).map ((intersectionOpenFunctor V).map j)
  let g := (Opens.toTopCat (Y V)).map ((P V).map j)
  let hf : MapsTo f (A V O U) (A V O W) := fun _ hx => hx
  let hg : MapsTo g (B V O U) (B V O W) := fun _ hx => hx
  change relativeSingularCochainsMap M f hf ≫
      relativeSingularCochainsMap M (e V U).hom (fun _ hx => hx) =
    relativeSingularCochainsMap M (e V W).hom (fun _ hx => hx) ≫
      relativeSingularCochainsMap M g hg
  rw [pairCochainPullback_comp,pairCochainPullback_comp]
  rfl

/-- The ordinary relative models coincide on all opens, including the
precise functorial restriction along ambient neighborhoods. -/
def relativeAdditiveCochainsOnOpen (K : Type) [Field K] :
    (intersectionOpenFunctor V).op ⋙ relativeAdditiveCochainPresheaf X O K ≅
      (P V).op ⋙ relativeAdditiveCochainPresheaf (Y V) ((P V).obj O) K := by
  let F := (forget₂ (ModuleCat.{0} K) Ab).mapHomologicalComplex (.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor Ab
  exact NatIso.ofComponents (fun W => F.mapIso (relativeCochainIso V O K W.unop)) (by
    intro W U j
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp,← F.map_comp]
    exact congrArg F.map (relativeCochainIso_naturality V O K j.unop))

#print axioms relativeAdditiveCochainsOnOpen

/-- The section identification over the top ambient open takes ordinary
relative restriction to the ordinary relative class on the open pair. -/
theorem relativeCochainsOnOpen_top_restriction (K : Type) [Field K] :
    (relativeCohomologyPresheafTopIso (ModuleCat.of K K) X (O : Set X) 6).inv ≫
      homologyMap ((relativeCochainPresheaf (ModuleCat.of K K) X (O : Set X)).map
        (Opens.infLELeft ⊤ V).op) 6 ≫ homologyMap (relativeCochainIso V O K ⊤).hom 6 =
    relativeSingularCohomologyMap (ModuleCat.of K K) (f V) (A := ((P V).obj O : Set (Y V)))
      (B := (O : Set X)) (fun _ hx => hx) 6 ≫
      (relativeCohomologyPresheafTopIso (ModuleCat.of K K) (Y V) ((P V).obj O : Set (Y V)) 6).inv := by
  let M := ModuleCat.of K K
  let j := (Opens.toTopCat X).map (Opens.infLELeft ⊤ V)
  let a : TopCat.of (⊤ : Opens X) ⟶ X := (⊤ : Opens X).inclusion'
  let t : TopCat.of (⊤ : Opens (Y V)) ⟶ Y V := (⊤ : Opens (Y V)).inclusion'
  let r := (e V (⊤ : Opens X)).hom
  change homologyMap (relativeSingularCochainsMap M a (fun _ hx => hx)) 6 ≫
    homologyMap (relativeSingularCochainsMap M j (fun _ hx => hx)) 6 ≫
    homologyMap (relativeSingularCochainsMap M r (fun _ hx => hx)) 6 =
    homologyMap (relativeSingularCochainsMap M (f V) (fun _ hx => hx)) 6 ≫
    homologyMap (relativeSingularCochainsMap M t (fun _ hx => hx)) 6
  rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_comp]
  rw [pairCochainPullback_comp,pairCochainPullback_comp,pairCochainPullback_comp]
  rfl

#print axioms relativeCochainsOnOpen_top_restriction

end
end MumfordUpstream.RelativeSheafRationalComplex

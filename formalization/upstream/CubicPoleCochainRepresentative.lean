import MumfordUpstream.CubicPoleCochainClass
import MumfordUpstream.CubicChartTopCoefficient

/-! # A global pole section as an actual holomorphic cochain -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.TwoTermHypercohomology Mumford.DerivedSingleUnit
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev D := ModuleCat.{0} ℂ
private abbrev F := ambientGlobalSections
private abbrev G := complementGlobalSections
private abbrev B := ambientDoublePoleFiveForms
private abbrev X := ambientTop
private abbrev U := ambientComplement
private abbrev T := (Opens.toTopCat X).obj U
private abbrev W : Opens CompactAmbient := ⊤
private abbrev S := witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints
private abbrev K := Holomorphic.SheafComplex.sheafComplex AmbientModel U
private abbrev e := singleObjXSelf (.up ℤ) 5 (F.obj B)
private abbrev w := (complementExtendXAt 5).hom

local instance poleCochainRepresentativeFRightAdjoint : F.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) D).isRightAdjoint
local instance poleCochainRepresentativeFAdditive : F.Additive := Functor.additive_of_preserves_binary_products _
local instance poleCochainRepresentativeGRightAdjoint : G.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology ↥U) D).isRightAdjoint
local instance poleCochainRepresentativeGAdditive : G.Additive := Functor.additive_of_preserves_binary_products _

/-- The cochain has the holomorphic germ of the represented form, in the whole
open complement of the cubic. -/
theorem ambientDoublePoleComplementCochain_top_apply (a : GloballyRepresentedPoleForms 5 2 S) :
    (e.inv ≫ ambientDoublePoleComplementCochain.hom.f 5 ≫ G.map w ≫ (globalSectionsTopIso T).hom.app (K.X 5))
      ((globalPoleSectionsIso 5 2 S).inv a) =
      ((toSheafify (Opens.grothendieckTopology U) ((Holomorphic.Presheaf.presheafComplex AmbientModel U).X 5)).app
        (op (⊤ : Opens U)))
        (Holomorphic.HolomorphicPullback.pullback (Subtype.val : (⊤ : Opens U) → U) contMDiff_subtype_val 5
           (Holomorphic.HolomorphicPullback.pullback toWholeComplement toWholeComplement_holomorphic 5 a.val)) := by
  let g := lastTermInclusion ambientPoleDifferential 5
  let j := ambientPoleComplexInclusion
  let t := ambientComplementDirectImageIso.hom
  let a₀ := ambientSheafify.map (ambientPoleFormsInclusion 5 2 S)
  let a₁ := (extendXAt 5).inv
  let t₁ := (complementPushforwardSheaf.map w)
  let b := (globalSectionsTopIso X).hom.app B
  let u := ambientPoleFormsInclusion 5 2 S
  let J := Opens.grothendieckTopology CompactAmbient
  let β := ambientPoleToComplementGlobalCochains
  have hβ : β.hom.f 5 ≫ G.map w ≫ (globalSectionsTopIso T).hom.app (K.X 5) =
      (globalSectionsTopIso X).hom.app (ambientPoleComplex.obj.X 5) ≫
        ((j ≫ t).f 5 ≫ t₁).hom.app (op W) := by
    have hn := (globalSectionsTopIso T).hom.naturality w
    change G.map w ≫ (globalSectionsTopIso T).hom.app (K.X 5) =
      (globalSectionsTopIso T).hom.app (complementHolomorphicComplex.X 5) ≫ t₁.hom.app (op W) at hn
    rw [hn, ← Category.assoc, ambientPoleToComplementGlobalCochains_f, Category.assoc]
    rfl
  let e' := singleObjXSelf (.up ℤ) 5 B
  have hg : (mapSingleIso F B 5).inv.hom.f 5 = e.hom ≫ F.map e'.inv :=
    singleMapHomologicalComplex_inv_app_self F (.up ℤ) 5 B
  have hc : e.inv ≫ ambientDoublePoleComplementCochain.hom.f 5 ≫ G.map w ≫ (globalSectionsTopIso T).hom.app (K.X 5) =
      b ≫ (a₀ ≫ a₁ ≫ t.f 5 ≫ t₁).hom.app (op W) := by
    change e.inv ≫ (((mapSingleIso F B 5).inv.hom.f 5 ≫ F.map (g.hom.f 5)) ≫ β.hom.f 5) ≫
        G.map w ≫ (globalSectionsTopIso T).hom.app (K.X 5) = _
    rw [hg]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hβ]
    have hu : F.map e'.inv ≫ F.map (g.hom.f 5) ≫ (globalSectionsTopIso X).hom.app (ambientPoleComplex.obj.X 5) =
        b ≫ (e'.inv ≫ g.hom.f 5).hom.app (op W) := by
      rw [← Category.assoc, ← F.map_comp]
      exact (globalSectionsTopIso X).hom.naturality (e'.inv ≫ g.hom.f 5)
    have hv : (e'.inv ≫ g.hom.f 5) ≫ (j ≫ t).f 5 ≫ t₁ = a₀ ≫ a₁ ≫ t.f 5 ≫ t₁ := by
      have h := ambientPoleToComplementDeRham_lastTerm_f ambientComplementDeRham_six_isZero
      change g.hom.f 5 ≫ j.f 5 = e'.hom ≫ a₀ ≫ a₁ at h
      have h' : e'.inv ≫ g.hom.f 5 ≫ j.f 5 = a₀ ≫ a₁ := by
        exact (congrArg (e'.inv ≫ ·) h).trans (by simp only [Iso.inv_hom_id_assoc])
      have hi := congrArg (fun f => f ≫ t.f 5 ≫ t₁) h'
      simpa only [HomologicalComplex.comp_f, Category.assoc] using hi
    rw [← Category.assoc (F.map (g.hom.f 5)), ← Category.assoc (F.map e'.inv), hu, Category.assoc]
    exact congrArg (fun m => b ≫ m.hom.app (op W)) hv
  rw [hc]
  have hsa : b ((globalPoleSectionsIso 5 2 S).inv a) = (toSheafify J (ambientPolePresheaf 5 2 S)).app (op W) a := by
    let E := (globalSectionsTopIso X).app B
    let i := (ambientPoleUnderlyingIso 5 2 S).app (op W)
    change E.hom ((i.hom ≫ E.inv) a) = i.hom a
    rw [ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom E.inv_hom_id (i.hom a)
  let ca : (ambientPolePresheaf 5 2 S).obj (op W) := a
  have hs := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op W)) (toSheafify_naturality J u).symm) ca
  change ((toSheafify J (ambientPolePresheaf 5 2 S)).app (op W) ≫ a₀.hom.app (op W)) a =
    (u.app (op W) ≫ (toSheafify J (ambientComplementPresheafDeRham.X 5)).app (op W)) a at hs
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hs
  change ((a₁ ≫ t.f 5 ≫ t₁).hom.app (op W)) (a₀.hom.app (op W) (b ((globalPoleSectionsIso 5 2 S).inv a))) = _
  rw [hsa, hs]
  exact ambientComplementDirectImage_top_apply 5 a.val

#print axioms ambientDoublePoleComplementCochain_top_apply

end

end MumfordUpstream.CubicAmbientTopology

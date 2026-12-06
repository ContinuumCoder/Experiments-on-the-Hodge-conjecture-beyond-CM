import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafComplex
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafSections
import OAI.AlgebraicGeometry.Comparison.Betti.Cech.PushforwardFunctor

/-! The complex of holomorphic form sheaves pulls back by the ordinary
holomorphic pullback on each open set. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

def holomorphicTopHom : TopCat.of M ⟶ TopCat.of N :=
  TopCat.ofHom ⟨f,hf.continuous⟩

private abbrev T := holomorphicTopHom f hf
private abbrev C := ModuleCat.{0} ℂ
private abbrev pre (U : Opens N) := (Opens.map (T f hf)).obj U
private abbrev P := TopCat.Sheaf.pushforward C (T f hf)

local instance nativeHoloDirectImageAdditive : (P f hf).Additive := ⟨by intros; rfl⟩
local instance nativeHoloDirectImageZero : (P f hf).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private def onOpen (U : Opens N) : ↥(pre f hf U) → U := fun x => ⟨f x.val,x.property⟩

private theorem onOpen_holomorphic (U : Opens N) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (onOpen f hf U) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact hf.comp (contMDiff_subtype_val (U := pre f hf U))

private def sectionsPullback : Holomorphic.Presheaf.presheafOfComplexes F N ⟶
    (Opens.map (T f hf)).op ⋙ Holomorphic.Presheaf.presheafOfComplexes E M where
  app U := Holomorphic.HolomorphicPullback.pullbackCochainMap (onOpen f hf U.unop) (onOpen_holomorphic f hf U.unop)
  naturality U V i := by
    let h := leOfHom i.unop
    let h' : pre f hf V.unop ≤ pre f hf U.unop := fun _ hx => h hx
    let a := onOpen f hf U.unop
    let b := onOpen f hf V.unop
    let c := Opens.inclusion h
    let d := Opens.inclusion h'
    let ha := onOpen_holomorphic f hf U.unop
    let hb := onOpen_holomorphic f hf V.unop
    let hc := contMDiff_inclusion (I := 𝓘(ℂ, F)) (n := ∞) h
    let hd := contMDiff_inclusion (I := 𝓘(ℂ, E)) (n := ∞) h'
    change Holomorphic.HolomorphicPullback.pullbackCochainMap c hc ≫
      Holomorphic.HolomorphicPullback.pullbackCochainMap b hb =
      Holomorphic.HolomorphicPullback.pullbackCochainMap a ha ≫
        Holomorphic.HolomorphicPullback.pullbackCochainMap d hd
    rw [← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp,
      ← Holomorphic.HolomorphicPullback.pullbackCochainMap_comp]
    rfl

private abbrev S (Z : Type) [TopologicalSpace Z] :=
  sheafToPresheaf (Opens.grothendieckTopology Z) C

def holomorphicPresheafDirectPullback :
    Holomorphic.Presheaf.presheafComplex F N ⟶
      ((S N).mapHomologicalComplex (.up ℕ)).obj
        (((P f hf).mapHomologicalComplex (.up ℕ)).obj (Holomorphic.SheafComplex.sheafComplex E M)) :=
  Complex.Transpose.transposeMap (sectionsPullback f hf) ≫
  ((Cech.PushforwardFunctor.presheafDirectImage (T f hf)).mapHomologicalComplex (.up ℕ)).map
    ((Holomorphic.SheafComplex.complexSheafificationAdjunction M).unit.app
      (Holomorphic.Presheaf.presheafComplex E M))

def holomorphicSheafDirectPullback :
    Holomorphic.SheafComplex.sheafComplex F N ⟶
      ((P f hf).mapHomologicalComplex (.up ℕ)).obj (Holomorphic.SheafComplex.sheafComplex E M) :=
  ((Holomorphic.SheafComplex.complexSheafificationAdjunction N).homEquiv _ _).symm
    (holomorphicPresheafDirectPullback f hf)

theorem holomorphicSheafDirectPullback_unit :
    (Holomorphic.SheafComplex.complexSheafificationAdjunction N).unit.app
        (Holomorphic.Presheaf.presheafComplex F N) ≫
      ((S N).mapHomologicalComplex (.up ℕ)).map (holomorphicSheafDirectPullback f hf) =
    holomorphicPresheafDirectPullback f hf :=
  ((Holomorphic.SheafComplex.complexSheafificationAdjunction N).homEquiv _ _).apply_symm_apply _

/-- On actual sections the sheaf pullback is pullback of holomorphic
differential forms on the inverse-image open. -/
theorem holomorphicSheafDirectPullback_app (U : Opens N) (q : ℕ)
    (s : Holomorphic.DeRhamComplex.forms F U q) :
    ((holomorphicSheafDirectPullback f hf).f q).hom.app (op U)
      ((Holomorphic.SheafSections.holomorphicSheafSectionIso F N U q).hom s) =
      (Holomorphic.SheafSections.holomorphicSheafSectionIso E M (pre f hf U) q).hom
        (Holomorphic.HolomorphicPullback.pullback (onOpen f hf U)
          (onOpen_holomorphic f hf U) q s) := by
  have h := congrArg (fun k => (k.f q).app (op U) s) (holomorphicSheafDirectPullback_unit f hf)
  exact h

section Composition

variable {G L : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace L] [ChartedSpace G L] [IsManifold 𝓘(ℂ, G) ∞ L]
  (g : N → L) (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ g)

theorem holomorphicSheafDirectPullback_comp_f (q : ℕ) :
    (holomorphicSheafDirectPullback (g ∘ f) (hg.comp hf)).f q =
      (holomorphicSheafDirectPullback g hg).f q ≫ (P g hg).map ((holomorphicSheafDirectPullback f hf).f q) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let e := Holomorphic.SheafSections.holomorphicSheafSectionIso G L U.unop q
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  change ((holomorphicSheafDirectPullback (g ∘ f) (hg.comp hf)).f q).hom.app U (e.hom s) =
    ((holomorphicSheafDirectPullback f hf).f q).hom.app (op (pre g hg U.unop))
      (((holomorphicSheafDirectPullback g hg).f q).hom.app U (e.hom s))
  change ((holomorphicSheafDirectPullback (g ∘ f) (hg.comp hf)).f q).hom.app (op U.unop) (e.hom s) =
    ((holomorphicSheafDirectPullback f hf).f q).hom.app (op (pre g hg U.unop))
      (((holomorphicSheafDirectPullback g hg).f q).hom.app (op U.unop) (e.hom s))
  rw [show e.hom s = (Holomorphic.SheafSections.holomorphicSheafSectionIso G L U.unop q).hom s from rfl,
    holomorphicSheafDirectPullback_app,holomorphicSheafDirectPullback_app,holomorphicSheafDirectPullback_app,
    ← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

end Composition

#print axioms holomorphicSheafDirectPullback_unit
#print axioms holomorphicSheafDirectPullback_app
#print axioms holomorphicSheafDirectPullback_comp_f

end
end MumfordUpstream.NativeHolomorphicSheafPullback

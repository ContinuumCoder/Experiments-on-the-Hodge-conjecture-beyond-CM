import MumfordUpstream.CubicComplementDirectImage
import MumfordUpstream.CubicAmbientPoleDerived
import Mumford.DerivedOpenSupport

/-! # The pole map to the actual hypercohomology of the open complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Functor
open Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev X := ambientTop
private abbrev U := ambientComplement
private abbrev T := (Opens.toTopCat X).obj U
private abbrev C := ModuleCat.{0} ℂ
private abbrev CSh (M : TopCat.{0}) := TopCat.Sheaf C M
private def Γ (M : TopCat.{0}) : CSh M ⥤ C := Sheaf.Γ (Opens.grothendieckTopology M) C
private abbrev J := complementPushforwardSheaf

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (CSh T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance (M : TopCat.{0}) : (Γ M).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology M) C).isRightAdjoint
local instance (M : TopCat.{0}) : (Γ M).Additive := Functor.additive_of_preserves_binary_products _
local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) C).isRightAdjoint
local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _
local instance : J.Additive where map_add := by intros; rfl

private theorem complementPushforward_preservesInjectives : J.PreservesInjectiveObjects := by
  let j : T ⟶ X := U.inclusion'
  let h : Topology.IsOpenEmbedding j := U.isOpenEmbedding
  let : h.functor.IsContinuous (Opens.grothendieckTopology T) (Opens.grothendieckTopology X) :=
    Topology.IsOpenEmbedding.functor_isContinuous h
  let : (Opens.map j).IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology T) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map j
    · exact coverPreserving_opens_map j
  let R := h.sheafPullback C
  let adj : R ⊣ J := h.isOpenMap.adjunction.sheafPushforwardContinuous
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology X)
  let : R.PreservesMonomorphisms := by
    constructor
    intro A B f hf
    let F := sheafToPresheaf (Opens.grothendieckTopology T) C
    apply F.mono_of_mono_map
    apply (NatTrans.mono_iff_mono_app _).2
    intro W
    change Mono (((sheafToPresheaf (Opens.grothendieckTopology X) C).map f).app (h.functor.op.obj W))
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

def globalSectionsTopIso (M : TopCat.{0}) : Γ M ≅
    (sheafSections (Opens.grothendieckTopology M) C).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens M))

private def complementGlobalSectionsIso : J ⋙ ambientGlobalSections ≅ Γ T :=
  isoWhiskerLeft J (globalSectionsTopIso X) ≪≫ Iso.refl _ ≪≫ (globalSectionsTopIso T).symm

/-- Derived sections of the open direct image agree with derived sections
over the open complement. -/
def derivedComplementSectionsIso : J.rightDerivedFunctorPlus ⋙ ambientGlobalSections.rightDerivedFunctorPlus ≅
    (Γ T).rightDerivedFunctorPlus := by
  letI := complementPushforward_preservesInjectives
  exact (rightDerivedCompositionIsoOfPreservesInjectives J ambientGlobalSections).symm ≪≫
    rightDerivedNatIso complementGlobalSectionsIso

/-- The derived comparison retains the actual termwise equality of sections
under open direct image. -/
theorem derivedComplementSectionsIso_unit (L : CochainComplex.Plus (CSh T)) :
    ambientGlobalSections.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L) ≫
      ambientGlobalSections.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app L) ≫
      (derivedComplementSectionsIso.app (DerivedCategory.Plus.Q.obj L)).hom =
    (DerivedCategory.Plus.Q (C := C)).map
      ((mapCochainComplexPlusCompNatIso J ambientGlobalSections complementGlobalSectionsIso).hom.app L) ≫
      (Γ T).rightDerivedFunctorPlusUnit.app L := by
  let : J.PreservesInjectiveObjects := complementPushforward_preservesInjectives
  exact rightDerivedCompNatIso_normalized J ambientGlobalSections complementGlobalSectionsIso (fun K => by
    have (i : ℤ) : Injective ((J.mapCochainComplexPlus.obj
        ((InjectiveObject.ι (CSh T)).mapCochainComplexPlus.obj K)).obj.X i) := by
      change Injective (J.obj (K.obj.X i).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective ambientGlobalSections _) L

def complementHolomorphicComplexPlus : CochainComplex.Plus (CSh T) :=
  ⟨complementHolomorphicComplex, 0, by
    apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
    intro n hn
    apply HomologicalComplex.isZero_extend_X
    intro i hi
    have he : (i : ℤ) = n := by simpa [ComplexShape.embeddingUpIntGE] using hi
    omega⟩

private def ambientPoleToComplementPushforward : ambientPoleComplex ⟶
    J.mapCochainComplexPlus.obj complementHolomorphicComplexPlus :=
  (CochainComplex.Plus.fullyFaithfulι AmbientComplexSheaves).preimage
    (ambientPoleComplexInclusion ≫ ambientComplementDirectImageIso.hom)

/-- The canonical pole-to-complement map, with the derived open direct
image rather than termwise direct image as target. -/
def ambientPoleToDerivedComplement : DerivedCategory.Plus.Q.obj ambientPoleComplex ⟶
    J.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus) :=
  DerivedCategory.Plus.Q.map ambientPoleToComplementPushforward ≫
    J.rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus

abbrev complementHolomorphicHypercohomology (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C n

abbrev complementGlobalSections : CSh T ⥤ C := Γ T

/-- The inclusion of the pole complex induces a map to actual degree-five
holomorphic de Rham hypercohomology of the open complement. -/
def ambientPoleToComplementHypercohomology : (ambientHypercohomology 5).obj ambientPoleComplex ⟶
    (complementHolomorphicHypercohomology 5).obj complementHolomorphicComplexPlus :=
  (DerivedCategory.Plus.homologyFunctor C 5).map
    ((ambientGlobalSections.rightDerivedFunctorPlus).map ambientPoleToDerivedComplement ≫
      (derivedComplementSectionsIso.app (DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus)).hom)

/-- The underived cochain map from global pole sections to the global
holomorphic forms of the complement. -/
def ambientPoleToComplementGlobalCochains : ambientGlobalSections.mapCochainComplexPlus.obj ambientPoleComplex ⟶
    (Γ T).mapCochainComplexPlus.obj complementHolomorphicComplexPlus :=
  ambientGlobalSections.mapCochainComplexPlus.map ambientPoleToComplementPushforward ≫
    (mapCochainComplexPlusCompNatIso J ambientGlobalSections complementGlobalSectionsIso).hom.app
      complementHolomorphicComplexPlus

/-- Evaluation at the whole complement identifies every component with the
underlying sheaf inclusion on the whole ambient space. -/
theorem ambientPoleToComplementGlobalCochains_f (i : ℤ) :
    ambientPoleToComplementGlobalCochains.hom.f i ≫
        (globalSectionsTopIso T).hom.app (complementHolomorphicComplex.X i) =
      (globalSectionsTopIso X).hom.app (ambientPoleComplex.obj.X i) ≫
        ((ambientPoleComplexInclusion ≫ ambientComplementDirectImageIso.hom).f i).hom.app
          (op (⊤ : Opens CompactAmbient)) := by
  let P := (ambientPoleComplexInclusion ≫ ambientComplementDirectImageIso.hom).f i
  let e := (globalSectionsTopIso T).hom.app (complementHolomorphicComplex.X i)
  let v := (globalSectionsTopIso X).hom.app (J.obj (complementHolomorphicComplex.X i))
  let a := (globalSectionsTopIso X).hom.app (ambientPoleComplex.obj.X i)
  let w := P.hom.app (op (⊤ : Opens CompactAmbient))
  have hv : complementGlobalSectionsIso.hom.app (complementHolomorphicComplex.X i) ≫ e = v := by
    let E := (globalSectionsTopIso T).app (complementHolomorphicComplex.X i)
    change (v ≫ (𝟙 _ ≫ E.inv)) ≫ E.hom = v
    rw [Category.id_comp, Category.assoc, E.inv_hom_id]
    exact Category.comp_id v
  have hn : ambientGlobalSections.map P ≫ v = a ≫ w := (globalSectionsTopIso X).hom.naturality P
  change (ambientGlobalSections.map P ≫ ((mapCochainComplexPlusCompNatIso J ambientGlobalSections
    complementGlobalSectionsIso).hom.app complementHolomorphicComplexPlus).hom.f i) ≫ e = a ≫ w
  rw [mapCochainComplexPlusCompNatIso_hom_f, Category.assoc]
  change ambientGlobalSections.map P ≫ (complementGlobalSectionsIso.hom.app (complementHolomorphicComplex.X i) ≫ e) = a ≫ w
  exact (congrArg (ambientGlobalSections.map P ≫ ·) hv).trans hn

theorem ambientPoleToComplementHypercohomology_unit :
    (DerivedCategory.Plus.homologyFunctor C 5).map
        (ambientGlobalSections.rightDerivedFunctorPlusUnit.app ambientPoleComplex) ≫
      ambientPoleToComplementHypercohomology =
    (DerivedCategory.Plus.homologyFunctor C 5).map
      ((DerivedCategory.Plus.Q (C := C)).map ambientPoleToComplementGlobalCochains ≫
        (Γ T).rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus) := by
  let F := ambientGlobalSections
  let H := DerivedCategory.Plus.homologyFunctor C 5
  let Q := DerivedCategory.Plus.Q (C := C)
  let K := complementHolomorphicComplexPlus
  let g := ambientPoleToComplementPushforward
  let e := (derivedComplementSectionsIso.app (DerivedCategory.Plus.Q.obj K)).hom
  let u := F.rightDerivedFunctorPlusUnit.app ambientPoleComplex
  let v := F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := AmbientComplexSheaves)).map g)
  let w := F.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K)
  let β := (mapCochainComplexPlusCompNatIso J F complementGlobalSectionsIso).hom.app K
  have hn : u ≫ v = Q.map (F.mapCochainComplexPlus.map g) ≫
      F.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) :=
    (F.rightDerivedFunctorPlusUnit.naturality g).symm
  unfold ambientPoleToComplementHypercohomology ambientPoleToDerivedComplement ambientPoleToComplementGlobalCochains
  rw [← H.map_comp, F.rightDerivedFunctorPlus.map_comp]
  change H.map (u ≫ ((v ≫ w) ≫ e)) = H.map
    (Q.map (F.mapCochainComplexPlus.map g ≫ β) ≫ (Γ T).rightDerivedFunctorPlusUnit.app K)
  apply congrArg H.map
  calc
    _ = (u ≫ v) ≫ w ≫ e := by simp only [Category.assoc]
    _ = Q.map (F.mapCochainComplexPlus.map g) ≫
        (F.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫ w ≫ e) := by
      rw [hn, Category.assoc]
    _ = _ := by rw [derivedComplementSectionsIso_unit, Q.map_comp, Category.assoc]

#print axioms derivedComplementSectionsIso
#print axioms ambientPoleToComplementHypercohomology
#print axioms ambientPoleToComplementHypercohomology_unit
#print axioms ambientPoleToComplementGlobalCochains_f

end

end MumfordUpstream.CubicAmbientTopology

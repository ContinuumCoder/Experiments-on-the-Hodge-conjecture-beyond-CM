import Mathlib.Topology.Sheaves.Sheafify
import Mumford.DerivedOpenSupport

/-!
# Derived sections of rational direct images

For the map of topological spaces underlying the smooth family in §2.4,
derived sections of its native derived rational direct image compute the
cohomology of the total space. The comparison is natural in the complex
on the total space. No cohomological-dimension or local-triviality
assumption is needed for this comparison.
-/

namespace Mumford.CurveDerivedPushforward

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open CategoryTheory.Functor CochainComplex.Plus
open Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance rationalHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalHasDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance rationalModuleDerivedCategory : HasDerivedCategory Coeff :=
  HasDerivedCategory.standard _

local instance rationalGlobalSectionsRightAdjoint (X : TopCat.{0}) :
    (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance rationalGlobalSectionsAdditive (X : TopCat.{0}) :
    (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance rationalSheafPushforwardAdditive {X S : TopCat.{0}} (f : X ⟶ S) :
    (rationalSheafPushforward f).Additive where
  map_add := by
    intro A B g h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private theorem stalkPullback_natural {X S : TopCat.{0}} (f : X ⟶ S)
    {A B : S.Presheaf Coeff} (g : A ⟶ B) (x : X) :
    (TopCat.Presheaf.stalkFunctor Coeff (f x)).map g ≫ TopCat.Presheaf.stalkPullbackHom Coeff f B x =
      TopCat.Presheaf.stalkPullbackHom Coeff f A x ≫ (TopCat.Presheaf.stalkFunctor Coeff x).map
        ((TopCat.Presheaf.pullback Coeff f).map g) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hx
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.germ_stalkPullbackHom,
    TopCat.Presheaf.germ_stalkPullbackHom_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact NatTrans.congr_app ((TopCat.Presheaf.pullbackPushforwardAdjunction Coeff f).unit.naturality g) _

private theorem stalkPresheafPullback_mono {X S : TopCat.{0}} (f : X ⟶ S)
    {A B : RationalSheaves S} (g : A ⟶ B) [Mono g] (x : X) :
    Mono ((TopCat.Presheaf.stalkFunctor Coeff x).map ((TopCat.Presheaf.pullback Coeff f).map g.1)) := by
  have := (TopCat.Presheaf.mono_iff_stalk_mono g).1 ‹Mono g› (f x)
  have : IsIso (TopCat.Presheaf.stalkPullbackHom Coeff f A.1 x) :=
    (TopCat.Presheaf.stalkPullbackIso Coeff f A.1 x).isIso_hom
  have : IsIso (TopCat.Presheaf.stalkPullbackHom Coeff f B.1 x) :=
    (TopCat.Presheaf.stalkPullbackIso Coeff f B.1 x).isIso_hom
  have : Mono (TopCat.Presheaf.stalkPullbackHom Coeff f A.1 x ≫
      (TopCat.Presheaf.stalkFunctor Coeff x).map ((TopCat.Presheaf.pullback Coeff f).map g.1)) := by
    rw [← stalkPullback_natural f g.1 x]
    infer_instance
  have hm : Mono (inv (TopCat.Presheaf.stalkPullbackHom Coeff f A.1 x) ≫
      (TopCat.Presheaf.stalkPullbackHom Coeff f A.1 x ≫
        (TopCat.Presheaf.stalkFunctor Coeff x).map ((TopCat.Presheaf.pullback Coeff f).map g.1))) :=
    inferInstance
  simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hm

/-- The genuine inverse image of rational sheaves preserves monomorphisms.
The proof tests at stalks and uses that sheafification preserves stalks. -/
theorem rationalPullback_preservesMonomorphisms {X S : TopCat.{0}} (f : X ⟶ S) :
    (TopCat.Sheaf.pullback Coeff f).PreservesMonomorphisms := by
  let P := TopCat.Presheaf.pullback Coeff f
  let G := TopCat.Sheaf.forget Coeff S ⋙ P ⋙ presheafToSheaf (Opens.grothendieckTopology X) Coeff
  have hG : G.PreservesMonomorphisms := by
    constructor
    intro A B g hg
    apply (TopCat.Presheaf.mono_iff_stalk_mono (G.map g)).2
    intro x
    let T := TopCat.Presheaf.stalkFunctor Coeff x
    let u (V : X.Presheaf Coeff) : V ⟶ ((presheafToSheaf (Opens.grothendieckTopology X) Coeff).obj V).1 :=
      CategoryTheory.toSheafify (Opens.grothendieckTopology X) V
    have : IsIso (T.map (u (P.obj A.1))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Coeff (P.obj A.1)
    have : IsIso (T.map (u (P.obj B.1))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Coeff (P.obj B.1)
    have := stalkPresheafPullback_mono f g x
    have he : T.map (P.map g.1) ≫ T.map (u (P.obj B.1)) =
        T.map (u (P.obj A.1)) ≫ T.map (G.map g).1 := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun k => T.map k)
        ((sheafificationAdjunction (Opens.grothendieckTopology X) Coeff).unit.naturality (P.map g.1))
    have : Mono (T.map (u (P.obj A.1)) ≫ T.map (G.map g).1) := by
      rw [← he]
      infer_instance
    have hm : Mono (inv (T.map (u (P.obj A.1))) ≫ (T.map (u (P.obj A.1)) ≫ T.map (G.map g).1)) :=
      inferInstance
    simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hm
  exact (Functor.PreservesMonomorphisms.iso_iff (TopCat.Sheaf.pullbackIso Coeff f)).2 hG

/-- Direct image for a continuous map carries injective rational sheaves
to injective rational sheaves. -/
theorem rationalPushforward_preservesInjectives {X S : TopCat.{0}} (f : X ⟶ S) :
    (rationalSheafPushforward f).PreservesInjectiveObjects := by
  let := rationalPullback_preservesMonomorphisms f
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction Coeff f)

/-- The actual derived global-section complex of a rational direct image
is naturally isomorphic to the derived global sections on the total space. -/
def derivedSections_pushforwardIso {X S : TopCat.{0}} (f : X ⟶ S) :
    derivedRationalPushforward f ⋙ derivedRationalGlobalSections S ≅ derivedRationalGlobalSections X := by
  letI := rationalPushforward_preservesInjectives f
  let F := rationalSheafPushforward f ⋙ rationalGlobalSections S
  let G := rationalGlobalSections X
  let ι := CochainComplex.Plus.ι (RationalSheaves X)
  let e := F.mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft ι (NatIso.mapHomologicalComplex (rationalGlobalSections_pushforwardIso f) (.up ℤ)) ≪≫
    G.mapCochainComplexPlusCompι.symm
  let e' : F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus :=
    ((CochainComplex.Plus.fullyFaithfulι Coeff).whiskeringRight (CochainComplex.Plus (RationalSheaves X))).preimageIso e
  let eR : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
    Functor.rightDerivedNatIso F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
      F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) (isoWhiskerRight e' DerivedCategory.Plus.Q)
  exact (Mumford.DerivedOpenSupport.derivedCompositionOfInjectives
    (rationalSheafPushforward f) (rationalGlobalSections S)).symm ≪≫ eR

/-- The cohomological comparison induced by the derived global-section
isomorphism. In degree five this is the total-space side of §2.4. -/
def hypercohomology_pushforwardIso {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ)
    (K : DerivedCategory.Plus (RationalSheaves X)) :
    (rationalHypercohomology S n).obj ((derivedRationalPushforward f).obj K) ≅
      (rationalHypercohomology X n).obj K :=
  (DerivedCategory.Plus.homologyFunctor Coeff n).mapIso ((derivedSections_pushforwardIso f).app K)

/-- The native rational direct image of the constant sheaf of the total space. -/
def directImageConstant {X S : TopCat.{0}} (f : X ⟶ S) :
    DerivedCategory.Plus (RationalSheaves S) :=
  (derivedRationalPushforward f).obj (constantRationalComplex X)

private abbrev sheafTStructure (S : TopCat.{0}) :=
  DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).CommShift ℤ := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (S : TopCat.{0}) : (derivedRationalGlobalSections S).IsTriangulated := by
  change (rationalGlobalSections S).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

/-- Right derivation preserves a lower cohomological bound by taking an
injective resolution with that lower bound. -/
theorem rightDerivedFunctorPlus_isGE {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    (K : DerivedCategory.Plus A) (n : ℤ) [K.IsGE n] : (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  let L' := (InjectiveObject.ι A).mapCochainComplexPlus.obj L
  have hL' : L'.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι A).mapHomologicalComplex (.up ℤ)).obj L.obj) n
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  let M := F.mapCochainComplexPlus.obj L'
  have hM : M.obj.IsStrictlyGE n := by
    rw [CochainComplex.isStrictlyGE_iff] at hL' ⊢
    intro i hi
    change IsZero (F.obj (L'.obj.X i))
    exact Functor.map_isZero F (hL' i hi)
  have hQ : (DerivedCategory.Plus.Q.obj M).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj M.obj).IsGE n
    infer_instance
  have e₀ : IsIso (F.rightDerivedFunctorPlusUnit.app L') := by
    dsimp [L']
    infer_instance
  let eΓ : DerivedCategory.Plus.Q.obj M ≅ F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app L') ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso eΓ n

/-- The bound for the derived global sections of rational sheaves. -/
theorem derivedSections_isGE (S : TopCat.{0}) (K : DerivedCategory.Plus (RationalSheaves S)) (n : ℤ)
    [K.IsGE n] : ((derivedRationalGlobalSections S).obj K).IsGE n :=
  rightDerivedFunctorPlus_isGE (rationalGlobalSections S) K n

/-- Inclusion of the first Leray filtration step via the lower
truncation of the native derived direct image. -/
def lerayStepOne {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    (rationalHypercohomology S n).obj (((sheafTStructure S).truncLT n).obj (directImageConstant f)) ⟶
      rationalSheafCohomology X n (constantRationalSheaf X) :=
  (rationalHypercohomology S n).map (((sheafTStructure S).truncLTι n).app (directImageConstant f)) ≫
    (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom

/-- The native Leray edge target, before identifying its degree-zero
sections with a subspace of the cohomology of an actual fiber. -/
def lerayEdge {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    rationalSheafCohomology X n (constantRationalSheaf X) ⟶
      (rationalHypercohomology S n).obj (((sheafTStructure S).truncGE n).obj (directImageConstant f)) :=
  (hypercohomology_pushforwardIso f n (constantRationalComplex X)).inv ≫
    (rationalHypercohomology S n).map (((sheafTStructure S).truncGEπ n).app (directImageConstant f))

/-- The first native Leray filtration step is the kernel of the edge
arrow, by the actual truncation triangle and derived sections. -/
theorem lerayStepOne_range_eq_ker_edge {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    LinearMap.range (lerayStepOne f n).hom = LinearMap.ker (lerayEdge f n).hom := by
  let T := ((sheafTStructure S).triangleLTGE n).obj (directImageConstant f)
  let Γ := derivedRationalGlobalSections S
  let : Γ.CommShift ℤ := inferInstanceAs ((derivedRationalGlobalSections S).CommShift ℤ)
  let : Γ.IsTriangulated := inferInstanceAs ((derivedRationalGlobalSections S).IsTriangulated)
  let B := Γ.mapTriangle.obj T
  have hT : T ∈ distTriang _ := (sheafTStructure S).triangleLTGE_distinguished n (directImageConstant f)
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  have h := (H.map_distinguished_exact B (Γ.map_distinguished _ hT)).moduleCat_range_eq_ker
  let e := hypercohomology_pushforwardIso f n (constantRationalComplex X)
  let p := H.map B.mor₁
  let q := H.map B.mor₂
  change LinearMap.range p.hom = LinearMap.ker q.hom at h
  change LinearMap.range ((p ≫ e.hom).hom) = LinearMap.ker ((e.inv ≫ q).hom)
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    have hp : p u ∈ LinearMap.ker q.hom := h ▸ LinearMap.mem_range_self _ _
    have hp' := LinearMap.mem_ker.mp hp
    change q (e.inv (e.hom (p u))) = 0
    rw [← ConcreteCategory.comp_apply, e.hom_inv_id]
    exact hp'
  · intro hx
    have hx' : e.inv x ∈ LinearMap.ker q.hom := hx
    obtain ⟨u, hu⟩ := (show e.inv x ∈ LinearMap.range p.hom from h.symm ▸ hx')
    refine ⟨u, ?_⟩
    change e.hom (p u) = x
    rw [show p u = e.inv x from hu, ← ConcreteCategory.comp_apply, e.inv_hom_id]
    rfl

/-- The lower hypercohomology actually embeds in total-space cohomology.
The preceding term of the truncation long exact sequence vanishes by
left t-exactness of derived sections. -/
theorem lerayStepOne_injective {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    Function.Injective (lerayStepOne f n).hom := by
  let T := ((sheafTStructure S).triangleLTGE n).obj (directImageConstant f)
  let Γ := derivedRationalGlobalSections S
  let : Γ.CommShift ℤ := inferInstanceAs ((derivedRationalGlobalSections S).CommShift ℤ)
  let : Γ.IsTriangulated := inferInstanceAs ((derivedRationalGlobalSections S).IsTriangulated)
  let B := Γ.mapTriangle.obj T
  have hT : T ∈ distTriang _ := (sheafTStructure S).triangleLTGE_distinguished n (directImageConstant f)
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  have hex := (H.map_distinguished_exact B.invRotate (inv_rot_of_distTriang _
    (Γ.map_distinguished _ hT))).moduleCat_range_eq_ker
  have hB : B.obj₃.IsGE n := by
    change ((derivedRationalGlobalSections S).obj (((sheafTStructure S).truncGE n).obj (directImageConstant f))).IsGE n
    exact derivedSections_isGE S _ n
  have hprev : B.invRotate.obj₁.IsGE (n + 1) :=
    DerivedCategory.Plus.TStructure.t.isGE_shift B.obj₃ n (-1) (n + 1) (by omega)
  have hz : IsZero (H.obj B.invRotate.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isGE B.invRotate.obj₁ (n + 1) n (by omega)
  have hzero : H.map B.invRotate.mor₁ = 0 := hz.eq_of_src _ _
  change LinearMap.range (H.map B.invRotate.mor₁).hom = LinearMap.ker (H.map B.mor₁).hom at hex
  rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero] at hex
  have hp : Function.Injective (H.map B.mor₁).hom := LinearMap.ker_eq_bot.mp hex.symm
  exact (ConcreteCategory.bijective_of_isIso
    (hypercohomology_pushforwardIso f n (constantRationalComplex X)).hom).1.comp hp

/-- The first canonical Leray term, before the affine-curve collapse,
identifies with the kernel of the truncation edge. -/
def lerayStepOneEquivKernel {X S : TopCat.{0}} (f : X ⟶ S) (n : ℤ) :
    (rationalHypercohomology S n).obj (((sheafTStructure S).truncLT n).obj (directImageConstant f))
      ≃ₗ[ℚ] LinearMap.ker (lerayEdge f n).hom :=
  (LinearEquiv.ofInjective (lerayStepOne f n).hom (lerayStepOne_injective f n)).trans
    (LinearEquiv.ofEq _ _ (lerayStepOne_range_eq_ker_edge f n))

/-- The second arrow in a triangle induces an isomorphism when the
two adjacent homology objects from the first vertex vanish. -/
theorem homology_second_isIso_of_vanish {D A : Type*} [Category D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] [Category A] [Abelian A] (H : D ⥤ A) [H.IsHomological]
    (T : Triangle D) (hT : T ∈ distTriang D) (h₀ : IsZero (H.obj T.obj₁))
    (h₁ : IsZero (H.obj (T.obj₁⟦(1 : ℤ)⟧))) : IsIso (H.map T.mor₂) := by
  let L := (shortComplexOfDistTriangle T hT).map H
  let R := (shortComplexOfDistTriangle T.rotate (rot_of_distTriang _ hT)).map H
  have hL : L.Exact := H.map_distinguished_exact T hT
  have hR : R.Exact := H.map_distinguished_exact T.rotate (rot_of_distTriang _ hT)
  have hm : Mono L.g := (L.exact_iff_mono (h₀.eq_of_src _ _)).mp hL
  have he : Epi R.f := (R.exact_iff_epi (h₁.eq_of_tgt _ _)).mp hR
  exact (isIso_iff_mono_and_epi _).mpr ⟨hm, he⟩

private abbrev lowerDirectImage {X S : TopCat.{0}} (f : X ⟶ S) :=
  ((sheafTStructure S).truncLT 5).obj (directImageConstant f)

/-- The truncation of the direct image below degree four. -/
abbrev lowerDirectImageTail {X S : TopCat.{0}} (f : X ⟶ S) :=
  ((sheafTStructure S).truncLT 4).obj (lowerDirectImage f)

private abbrev directImageSliceFour {X S : TopCat.{0}} (f : X ⟶ S) :=
  ((sheafTStructure S).truncGE 4).obj (lowerDirectImage f)

/-- The standard degree-four rational derived direct image sheaf. -/
abbrev directImageSheafFour {X S : TopCat.{0}} (f : X ⟶ S) : RationalSheaves S :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4).obj (directImageConstant f)

private def sliceFourSheafIso {X S : TopCat.{0}} (f : X ⟶ S) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4).obj (directImageSliceFour f) ≅
      directImageSheafFour f := by
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4
  let T := ((sheafTStructure S).triangleLTGE 4).obj (lowerDirectImage f)
  have hT : T ∈ distTriang _ := (sheafTStructure S).triangleLTGE_distinguished _ _
  have ht₀ : T.obj₁.IsLE 3 := by
    change (lowerDirectImageTail f).IsLE (4 - 1)
    infer_instance
  have ht₁ : (T.obj₁⟦(1 : ℤ)⟧).IsLE 2 := (sheafTStructure S).isLE_shift T.obj₁ 3 1 2 (by decide)
  have hπ : IsIso (H.map T.mor₂) := homology_second_isIso_of_vanish H T hT
    (DerivedCategory.Plus.isZero_homology_of_isLE _ 3 4 (by decide))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ 2 4 (by decide))
  let U := ((sheafTStructure S).triangleLTGE 5).obj (directImageConstant f)
  have hU : U ∈ distTriang _ := (sheafTStructure S).triangleLTGE_distinguished _ _
  have hu : U.obj₃.IsGE 5 := by
    change (((sheafTStructure S).truncGE 5).obj (directImageConstant f)).IsGE 5
    infer_instance
  have hu₀ : U.invRotate.obj₁.IsGE 6 := (sheafTStructure S).isGE_shift U.obj₃ 5 (-1) 6 (by decide)
  have hu₁ : (U.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE 5 :=
    (sheafTStructure S).isGE_shift U.invRotate.obj₁ 6 1 5 (by decide)
  have hi : IsIso (H.map U.mor₁) := homology_second_isIso_of_vanish H U.invRotate
    (inv_rot_of_distTriang _ hU)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 6 4 (by decide))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 5 4 (by decide))
  exact (asIso (H.map T.mor₂)).symm ≪≫ asIso (H.map U.mor₁)

/-- A derived object concentrated in one degree is that degree's
cohomology object placed in the same degree. -/
def singleDegreeIso {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (K : DerivedCategory.Plus A) (n : ℤ) [K.IsGE n] [K.IsLE n] :
    K ≅ (DerivedCategory.Plus.singleFunctor A n).obj ((DerivedCategory.Plus.homologyFunctor A n).obj K) := by
  obtain ⟨W, hw⟩ := Classical.indefiniteDescription _
    (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Plus.ι.obj K) n)
  let e := Classical.choice hw
  let e' := DerivedCategory.Plus.ι.preimageIso (e ≪≫ (DerivedCategory.Plus.singleFunctorιIso A n).symm.app W)
  let h := (DerivedCategory.Plus.homologyFunctor A n).mapIso e' ≪≫
    (DerivedCategory.homologyFunctor A n).mapIso ((DerivedCategory.Plus.singleFunctorιIso A n).app W) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).app W
  exact e' ≪≫ (DerivedCategory.Plus.singleFunctor A n).mapIso h.symm

private def sliceFourIso {X S : TopCat.{0}} (f : X ⟶ S) :
    directImageSliceFour f ≅ (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 4).obj (directImageSheafFour f) := by
  let K := directImageSliceFour f
  letI : (lowerDirectImage f).IsLE 4 := by
    change (lowerDirectImage f).IsLE (5 - 1)
    infer_instance
  exact singleDegreeIso K 4 ≪≫ (DerivedCategory.Plus.singleFunctor _ 4).mapIso (sliceFourSheafIso f)

/-- The hypercohomology of a sheaf in a single degree is its ordinary
sheaf cohomology with the indicated degree shift. -/
def degreeOfSheafPlacedIso (S : TopCat.{0}) (L : RationalSheaves S) (a n k : ℤ)
    (h : -a + n = k) :
    (rationalHypercohomology S n).obj ((DerivedCategory.Plus.singleFunctor (RationalSheaves S) a).obj L) ≅
      rationalSheafCohomology S k L := by
  let SF := DerivedCategory.Plus.singleFunctors (RationalSheaves S)
  let Γ := derivedRationalGlobalSections S
  let H := DerivedCategory.Plus.homologyFunctor Coeff 0
  let K := (SF.functor 0).obj L
  let eShift := (H.shiftIso (-a) n k h).app (Γ.obj K)
  exact (rationalHypercohomology S n).mapIso ((SF.shiftIso (-a) a 0 (neg_add_cancel a)).symm.app L) ≪≫
    (DerivedCategory.Plus.homologyFunctor Coeff n).mapIso ((Γ.commShiftIso (-a)).app K) ≪≫
    eShift

/-- The genuine H¹ of `R⁴ f_* ℚ` identifies with the kernel of the native
degree-five Leray edge when the lower direct-image tail has vanished in
degrees five and six. These two bounds are the remaining cohomological
dimension input from the affine curve. -/
def lerayDegreeOneEquivKernel {X S : TopCat.{0}} (f : X ⟶ S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    rationalSheafCohomology S 1 (directImageSheafFour f) ≃ₗ[ℚ] LinearMap.ker (lerayEdge f 5).hom := by
  let T := ((sheafTStructure S).triangleLTGE 4).obj (lowerDirectImage f)
  let Γ := derivedRationalGlobalSections S
  letI : Γ.CommShift ℤ := inferInstanceAs ((derivedRationalGlobalSections S).CommShift ℤ)
  let B := Γ.mapTriangle.obj T
  have hB := Γ.map_distinguished _ ((sheafTStructure S).triangleLTGE_distinguished 4 (lowerDirectImage f))
  let H := DerivedCategory.Plus.homologyFunctor Coeff 5
  have hv : IsZero (H.obj (B.obj₁⟦(1 : ℤ)⟧)) := h₆.of_iso
    (((DerivedCategory.Plus.homologyFunctor Coeff 0).shiftIso (1 : ℤ) 5 6 (by decide)).app B.obj₁)
  have hp : IsIso (H.map B.mor₂) := homology_second_isIso_of_vanish H B hB h₅ hv
  let e := asIso (H.map B.mor₂) ≪≫
    (rationalHypercohomology S 5).mapIso (sliceFourIso f) ≪≫
    degreeOfSheafPlacedIso S (directImageSheafFour f) 4 5 1 (by decide)
  exact e.symm.toLinearEquiv.trans (lerayStepOneEquivKernel f 5)

private abbrev upperDirectImage {X S : TopCat.{0}} (f : X ⟶ S) :=
  ((sheafTStructure S).truncGE 5).obj (directImageConstant f)

/-- The standard degree-five rational derived direct image sheaf. -/
abbrev directImageSheafFive {X S : TopCat.{0}} (f : X ⟶ S) : RationalSheaves S :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 5).obj (directImageConstant f)

/-- The degree-five Leray edge has target `H⁰(S,R⁵ f_* ℚ)` in native
sheaf cohomology. This calculation uses left t-exactness on the terms in
degrees above five, without an affine-curve cohomological dimension bound. -/
def lerayEdgeTargetIso {X S : TopCat.{0}} (f : X ⟶ S) :
    (rationalHypercohomology S 5).obj (upperDirectImage f) ≅ rationalSheafCohomology S 0 (directImageSheafFive f) := by
  let Γ := derivedRationalGlobalSections S
  letI : Γ.CommShift ℤ := inferInstanceAs ((derivedRationalGlobalSections S).CommShift ℤ)
  let H := DerivedCategory.Plus.homologyFunctor Coeff 5
  let Hs := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 5
  let T := ((sheafTStructure S).triangleLTGE 6).obj (upperDirectImage f)
  let B := Γ.mapTriangle.obj T
  have hT := (sheafTStructure S).triangleLTGE_distinguished 6 (upperDirectImage f)
  have hB := Γ.map_distinguished _ hT
  have ht₃ : T.obj₃.IsGE 6 := by
    change (((sheafTStructure S).truncGE 6).obj (upperDirectImage f)).IsGE 6
    infer_instance
  have hb₃ : B.obj₃.IsGE 6 := derivedSections_isGE S T.obj₃ 6
  have ht₀ : T.invRotate.obj₁.IsGE 7 := (sheafTStructure S).isGE_shift T.obj₃ 6 (-1) 7 (by decide)
  have ht₁ : (T.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE 6 :=
    (sheafTStructure S).isGE_shift T.invRotate.obj₁ 7 1 6 (by decide)
  have hb₀ : B.invRotate.obj₁.IsGE 7 := DerivedCategory.Plus.TStructure.t.isGE_shift B.obj₃ 6 (-1) 7 (by decide)
  have hb₁ : (B.invRotate.obj₁⟦(1 : ℤ)⟧).IsGE 6 :=
    DerivedCategory.Plus.TStructure.t.isGE_shift B.invRotate.obj₁ 7 1 6 (by decide)
  have ht : IsIso (Hs.map T.mor₁) := homology_second_isIso_of_vanish Hs T.invRotate (inv_rot_of_distTriang _ hT)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 7 5 (by decide))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 6 5 (by decide))
  have hb : IsIso (H.map B.mor₁) := homology_second_isIso_of_vanish H B.invRotate (inv_rot_of_distTriang _ hB)
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 7 5 (by decide))
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 6 5 (by decide))
  let U := ((sheafTStructure S).triangleLTGE 5).obj (directImageConstant f)
  have hU := (sheafTStructure S).triangleLTGE_distinguished 5 (directImageConstant f)
  have hu₀ : U.obj₁.IsLE 4 := by
    change (lowerDirectImage f).IsLE (5 - 1)
    infer_instance
  have hu₁ : (U.obj₁⟦(1 : ℤ)⟧).IsLE 3 := (sheafTStructure S).isLE_shift U.obj₁ 4 1 3 (by decide)
  have hu : IsIso (Hs.map U.mor₂) := homology_second_isIso_of_vanish Hs U hU
    (DerivedCategory.Plus.isZero_homology_of_isLE _ 4 5 (by decide))
    (DerivedCategory.Plus.isZero_homology_of_isLE _ 3 5 (by decide))
  have htge : T.obj₁.IsGE 5 := by
    change (((sheafTStructure S).truncLT 6).obj (upperDirectImage f)).IsGE 5
    infer_instance
  have htle : T.obj₁.IsLE 5 := by
    change (((sheafTStructure S).truncLT 6).obj (upperDirectImage f)).IsLE (6 - 1)
    infer_instance
  let e := singleDegreeIso T.obj₁ 5 ≪≫ (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 5).mapIso
    (asIso (Hs.map T.mor₁) ≪≫ (asIso (Hs.map U.mor₂)).symm)
  exact (asIso (H.map B.mor₁)).symm ≪≫ (rationalHypercohomology S 5).mapIso e ≪≫
    degreeOfSheafPlacedIso S (directImageSheafFive f) 5 5 0 (by decide)

/-- The degree-five Leray edge with its native degree-zero target. -/
def lerayEdgeToSheafFive {X S : TopCat.{0}} (f : X ⟶ S) :
    rationalSheafCohomology X 5 (constantRationalSheaf X) ⟶
      rationalSheafCohomology S 0 (directImageSheafFive f) :=
  lerayEdge f 5 ≫ (lerayEdgeTargetIso f).hom

/-- The canonical injection from `H¹(S,R⁴ f_* ℚ)` in degree five under
the stated affine-cohomological vanishing. -/
def lerayDegreeOneMap {X S : TopCat.{0}} (f : X ⟶ S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    rationalSheafCohomology S 1 (directImageSheafFour f) →ₗ[ℚ]
      rationalSheafCohomology X 5 (constantRationalSheaf X) :=
  (LinearMap.ker (lerayEdge f 5).hom).subtype.comp (lerayDegreeOneEquivKernel f h₅ h₆).toLinearMap

/-- Exactness of the actual degree-five Leray sequence at total-space
cohomology, with lower-tail vanishing separated from the truncation proof. -/
theorem lerayDegreeFive_exact {X S : TopCat.{0}} (f : X ⟶ S)
    (h₅ : IsZero ((rationalHypercohomology S 5).obj (lowerDirectImageTail f)))
    (h₆ : IsZero ((rationalHypercohomology S 6).obj (lowerDirectImageTail f))) :
    Function.Exact (lerayDegreeOneMap f h₅ h₆) (lerayEdgeToSheafFive f).hom := by
  apply LinearMap.exact_iff.mpr
  ext x
  constructor
  · intro hx
    have hz : (lerayEdge f 5).hom x = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (lerayEdgeTargetIso f).hom).1
      change (lerayEdgeTargetIso f).hom ((lerayEdge f 5).hom x) = (lerayEdgeTargetIso f).hom 0
      rw [map_zero]
      exact hx
    let y : LinearMap.ker (lerayEdge f 5).hom := ⟨x, LinearMap.mem_ker.mpr hz⟩
    obtain ⟨a, ha⟩ := (lerayDegreeOneEquivKernel f h₅ h₆).surjective y
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, rfl⟩
    let w := lerayDegreeOneEquivKernel f h₅ h₆ a
    change (lerayEdgeTargetIso f).hom ((lerayEdge f 5).hom w) = 0
    rw [LinearMap.mem_ker.mp w.property, map_zero]

#print axioms rationalPushforward_preservesInjectives
#print axioms hypercohomology_pushforwardIso
#print axioms derivedSections_isGE
#print axioms lerayStepOne_range_eq_ker_edge
#print axioms lerayStepOneEquivKernel
#print axioms lerayDegreeOneEquivKernel
#print axioms lerayEdgeTargetIso
#print axioms lerayDegreeFive_exact

end

end Mumford.CurveDerivedPushforward

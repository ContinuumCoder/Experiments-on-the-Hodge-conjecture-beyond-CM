import Mumford.DeligneIntersectionNaturality

/-!
# Derived rational cohomology relative to an open complement

For an open embedding `j : U ⟶ X`, the restriction between the two
actual derived global-section complexes comes from the constant-sheaf
map to derived pushforward. Its shifted cone defines relative derived
cohomology with respect to the open complement.
-/

namespace Mumford.DerivedOpenSupport

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open CategoryTheory.Functor CochainComplex.Plus
open Mumford.DeligneIntersectionComplex
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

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

local instance rationalSheafPushforwardAdditive {U X : TopCat.{0}} (j : U ⟶ X) :
    (rationalSheafPushforward j).Additive where
  map_add := by
    intro A B f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private theorem naivePullback_preservesMonomorphisms {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) : (hj.sheafPullback Coeff).PreservesMonomorphisms := by
  constructor
  intro A B f hm
  let F := sheafToPresheaf (Opens.grothendieckTopology U) Coeff
  apply F.mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).2
  intro V
  change Mono (((sheafToPresheaf (Opens.grothendieckTopology X) Coeff).map f).app
    (hj.functor.op.obj V))
  infer_instance

/-- Pushforward by an open embedding preserves the injectives used to
compute derived global sections. -/
theorem openPushforward_preservesInjectiveObjects {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) : (rationalSheafPushforward j).PreservesInjectiveObjects := by
  let := Topology.IsOpenEmbedding.functor_isContinuous hj
  let := naivePullback_preservesMonomorphisms j hj
  let adj : hj.sheafPullback Coeff ⊣ rationalSheafPushforward j :=
    hj.isOpenMap.adjunction.sheafPushforwardContinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

/-- Derived composition computed by a first functor that preserves injectives. -/
def derivedCompositionOfInjectives {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  let e : (F ⋙ G).mapCochainComplexPlus ≅ F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus := Iso.refl _
  let α : (F ⋙ G).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
    (isoWhiskerRight e _).hom ≫ (Functor.associator _ _ _).hom ≫
      whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight F.rightDerivedFunctorPlusUnit _ ≫ (Functor.associator _ _ _).hom
  haveI := (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (F ⋙ G)).isRightDerivedFunctor_of_isIso α
    (by
      intro K
      let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj K
      have (n : ℤ) : Injective ((F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)).obj.X n) := by
        change Injective (F.obj (K.obj.X n).obj)
        infer_instance
      have : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L)) := by
        simp only [G.rightDerivedFunctorPlusUnit_app]
        infer_instance
      dsimp [α]
      infer_instance)
  exact Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnit α (CochainComplex.Plus.quasiIso C)

/-- Derived sections of derived pushforward compute derived sections over
the open itself. -/
def derivedSections_openPushforwardIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) :
    derivedRationalPushforward j ⋙ derivedRationalGlobalSections X ≅ derivedRationalGlobalSections U := by
  letI := openPushforward_preservesInjectiveObjects j hj
  let F := rationalSheafPushforward j ⋙ rationalGlobalSections X
  let G := rationalGlobalSections U
  let ι := CochainComplex.Plus.ι (RationalSheaves U)
  let e := F.mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft ι (NatIso.mapHomologicalComplex (rationalGlobalSections_pushforwardIso j) (.up ℤ)) ≪≫
    G.mapCochainComplexPlusCompι.symm
  let e' : F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus :=
    ((CochainComplex.Plus.fullyFaithfulι Coeff).whiskeringRight (CochainComplex.Plus (RationalSheaves U))).preimageIso e
  let eR : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
    Functor.rightDerivedNatIso F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
      F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) (isoWhiskerRight e' DerivedCategory.Plus.Q)
  exact (derivedCompositionOfInjectives (rationalSheafPushforward j) (rationalGlobalSections X)).symm ≪≫ eR

/-- Restriction of the constant sheaf, in its adjoint form on the original space. -/
def constantSheafRestriction {U X : TopCat.{0}} (j : U ⟶ X) :
    constantRationalSheaf X ⟶ (rationalSheafPushforward j).obj (constantRationalSheaf U) :=
  ((constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).homEquiv (ModuleCat.of ℚ ℚ) _).symm
    ((constantSheafΓAdj (Opens.grothendieckTopology U) Coeff).unit.app _ ≫
      (rationalGlobalSections_pushforwardIso j).inv.app _)

/-- The derived constant-sheaf restriction used in the localization triangle. -/
def derivedConstantRestriction {U X : TopCat.{0}} (j : U ⟶ X) :
    constantRationalComplex X ⟶ (derivedRationalPushforward j).obj (constantRationalComplex U) := by
  let F := rationalSheafPushforward j
  let A := constantRationalSheaf U
  let K : CochainComplex.Plus (RationalSheaves U) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj A, ⟨0, inferInstance⟩⟩
  let L : CochainComplex.Plus (RationalSheaves X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (F.obj A), ⟨0, inferInstance⟩⟩
  let e : F.mapCochainComplexPlus.obj K ≅ L :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  exact (DerivedCategory.Plus.singleFunctor _ 0).map (constantSheafRestriction j) ≫
    (DerivedCategory.Plus.Q.mapIso e).inv ≫ F.rightDerivedFunctorPlusUnit.app K

/-- The native derived global sections of the constant rational sheaf. -/
def rationalSections (X : TopCat.{0}) : DerivedCategory.Plus Coeff :=
  (derivedRationalGlobalSections X).obj (constantRationalComplex X)

/-- Restriction of the actual derived global sections to the open. -/
def rationalSectionsRestriction {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) :
    rationalSections X ⟶ rationalSections U :=
  (derivedRationalGlobalSections X).map (derivedConstantRestriction j) ≫
    (derivedSections_openPushforwardIso j hj).hom.app (constantRationalComplex U)

/-- The shifted cone of the restriction of derived sections. Its
distinguished triangle has the given restriction as its middle arrow. -/
structure OpenSupportTriangle {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) where
  supported : DerivedCategory.Plus Coeff
  forgetSupport : supported ⟶ rationalSections X
  boundary : rationalSections U ⟶ supported⟦(1 : ℤ)⟧
  distinguished : Triangle.mk forgetSupport (rationalSectionsRestriction j hj) boundary ∈ distTriang _

def OpenSupportTriangle.triangle {U X : TopCat.{0}} {j : U ⟶ X} {hj : Topology.IsOpenEmbedding j}
    (T : OpenSupportTriangle j hj) : Triangle (DerivedCategory.Plus Coeff) :=
  Triangle.mk T.forgetSupport (rationalSectionsRestriction j hj) T.boundary

def openSupportTriangle {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) :
    OpenSupportTriangle j hj :=
  Classical.choice (by
    obtain ⟨S, f, g, h⟩ := distinguished_cocone_triangle₁ (rationalSectionsRestriction j hj)
    exact ⟨⟨S, f, g, h⟩⟩)

/-- Before taking derived sections, the same localization triangle lies in
the derived category of sheaves on the ambient space. -/
structure OpenSupportSheafTriangle {U X : TopCat.{0}} (j : U ⟶ X) where
  supported : DerivedCategory.Plus (RationalSheaves X)
  forgetSupport : supported ⟶ constantRationalComplex X
  boundary : (derivedRationalPushforward j).obj (constantRationalComplex U) ⟶ supported⟦(1 : ℤ)⟧
  distinguished : Triangle.mk forgetSupport (derivedConstantRestriction j) boundary ∈ distTriang _

def OpenSupportSheafTriangle.triangle {U X : TopCat.{0}} {j : U ⟶ X}
    (T : OpenSupportSheafTriangle j) : Triangle (DerivedCategory.Plus (RationalSheaves X)) :=
  Triangle.mk T.forgetSupport (derivedConstantRestriction j) T.boundary

def openSupportSheafTriangle {U X : TopCat.{0}} (j : U ⟶ X) : OpenSupportSheafTriangle j :=
  Classical.choice (by
    obtain ⟨S, f, g, h⟩ := distinguished_cocone_triangle₁ (derivedConstantRestriction j)
    exact ⟨⟨S, f, g, h⟩⟩)

/-- The support complex on the original space, prior to global sections. -/
def rationalSupportSheafComplex {U X : TopCat.{0}} (j : U ⟶ X) :=
  (openSupportSheafTriangle j).supported

local instance (X : TopCat.{0}) : (derivedRationalGlobalSections X).CommShift ℤ := by
  change (rationalGlobalSections X).rightDerivedFunctorPlus.CommShift ℤ
  infer_instance

local instance (X : TopCat.{0}) : (derivedRationalGlobalSections X).IsTriangulated := by
  change (rationalGlobalSections X).rightDerivedFunctorPlus.IsTriangulated
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Applying derived sections to the sheaf support triangle gives the
support triangle of global sections, with the same restriction map. -/
def supportSectionsTriangleIso {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) :
    (derivedRationalGlobalSections X).mapTriangle.obj (openSupportSheafTriangle j).triangle ≅
      (openSupportTriangle j hj).triangle := by
  let Γ := derivedRationalGlobalSections X
  letI : Γ.CommShift ℤ := inferInstanceAs ((derivedRationalGlobalSections X).CommShift ℤ)
  letI : Γ.IsTriangulated := inferInstanceAs ((derivedRationalGlobalSections X).IsTriangulated)
  let A := Γ.mapTriangle.obj (openSupportSheafTriangle j).triangle
  let B := (openSupportTriangle j hj).triangle
  let e := (derivedSections_openPushforwardIso j hj).app (constantRationalComplex U)
  have hA : A ∈ distTriang _ := Γ.map_distinguished _ (openSupportSheafTriangle j).distinguished
  have hB : B ∈ distTriang _ := (openSupportTriangle j hj).distinguished
  have h : A.rotate.mor₁ ≫ e.hom = (Iso.refl (rationalSections X)).hom ≫ B.rotate.mor₁ := by
    change Γ.map (derivedConstantRestriction j) ≫ e.hom = 𝟙 _ ≫ rationalSectionsRestriction j hj
    rw [Category.id_comp]
    rfl
  let i := isoTriangleOfIso₁₂ A.rotate B.rotate (rot_of_distTriang _ hA) (rot_of_distTriang _ hB)
    (Iso.refl (rationalSections X)) e h
  exact (rotate _).preimageIso i

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Coeff n

/-- Rational cohomology with supports in the complement of the open,
defined by derived sections relative to the open. -/
def rationalCohomologyWithSupport {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : Coeff := (H n).obj (openSupportTriangle j hj).supported

def supportHypercohomologyIso {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : (rationalHypercohomology X n).obj (rationalSupportSheafComplex j) ≅
      rationalCohomologyWithSupport j hj n :=
  (H n).mapIso (Triangle.π₁.mapIso (supportSectionsTriangleIso j hj))

def forgetSupportCohomology {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : rationalCohomologyWithSupport j hj n ⟶ rationalSheafCohomology X n (constantRationalSheaf X) :=
  (H n).map (openSupportTriangle j hj).forgetSupport

def restrictCohomology {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : rationalSheafCohomology X n (constantRationalSheaf X) ⟶
      rationalSheafCohomology U n (constantRationalSheaf U) :=
  (H n).map (rationalSectionsRestriction j hj)

theorem forgetSupport_comp_restrict {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : forgetSupportCohomology j hj n ≫ restrictCohomology j hj n = 0 :=
  ((shortComplexOfDistTriangle (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished).map (H n)).zero

/-- Exactness at the ordinary cohomology of the ambient space. -/
theorem exact_forgetSupport_restrict {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : (ShortComplex.mk (forgetSupportCohomology j hj n) (restrictCohomology j hj n)
      (forgetSupport_comp_restrict j hj n)).Exact :=
  (H n).map_distinguished_exact (openSupportTriangle j hj).triangle (openSupportTriangle j hj).distinguished

/-- The classes supported in the closed complement have image equal to
the kernel of restriction to the open. -/
theorem forgetSupport_range_eq_ker_restrict {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (n : ℤ) :
    (forgetSupportCohomology j hj n).hom.range = (restrictCohomology j hj n).hom.ker :=
  (exact_forgetSupport_restrict j hj n).moduleCat_range_eq_ker

/-- The connecting map from cohomology of the open to cohomology with
support in its closed complement, in the next degree. -/
def connectingCohomology {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : rationalSheafCohomology U n (constantRationalSheaf U) ⟶
      rationalCohomologyWithSupport j hj (n + 1) :=
  (H 0).homologySequenceδ (openSupportTriangle j hj).triangle n (n + 1) rfl

theorem restrict_comp_connecting {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : restrictCohomology j hj n ≫ connectingCohomology j hj n = 0 :=
  (H 0).comp_homologySequenceδ (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished n (n + 1) rfl

theorem connecting_comp_forgetSupport {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : connectingCohomology j hj n ≫ forgetSupportCohomology j hj (n + 1) = 0 :=
  (H 0).homologySequenceδ_comp (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished n (n + 1) rfl

/-- Exactness at (H^n(U,mathbf Q)). -/
theorem exact_restrict_connecting {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : (ShortComplex.mk (restrictCohomology j hj n) (connectingCohomology j hj n)
      (restrict_comp_connecting j hj n)).Exact :=
  (H 0).homologySequence_exact₃ (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished n (n + 1) rfl

/-- Exactness at supported cohomology in degree `n + 1`. -/
theorem exact_connecting_forgetSupport {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : (ShortComplex.mk (connectingCohomology j hj n) (forgetSupportCohomology j hj (n + 1))
      (connecting_comp_forgetSupport j hj n)).Exact :=
  (H 0).homologySequence_exact₁ (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished n (n + 1) rfl

/-- Six consecutive terms of the support long exact sequence, from
supported cohomology in degree `n` to cohomology of the open in degree `n+1`. -/
def supportLongExactSegment {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (n : ℤ) :
    ComposableArrows Coeff 5 :=
  (H 0).homologySequenceComposableArrows₅ (openSupportTriangle j hj).triangle n (n + 1) rfl

theorem supportLongExactSegment_exact {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (n : ℤ) : (supportLongExactSegment j hj n).Exact :=
  (H 0).homologySequenceComposableArrows₅_exact (openSupportTriangle j hj).triangle
    (openSupportTriangle j hj).distinguished n (n + 1) rfl

private theorem baseChange_range_eq_ker {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] (K : Type*) [Field K] [Algebra ℚ K]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (hexact : f.range = g.ker) :
    (f.baseChange K).range = (g.baseChange K).ker := by
  symm
  apply LinearMap.exact_iff.mp
  exact Module.Flat.lTensor_exact K (LinearMap.exact_iff.mpr hexact.symm)

private def filteredExactConnectingEquiv {K A B C D : Type*} [Field K]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K A] [Module K B] [Module K C] [Module K D]
    (r : A →ₗ[K] B) (δ : B →ₗ[K] C) (f : C →ₗ[K] D)
    (hrδ : r.range = δ.ker) (hδf : δ.range = f.ker)
    (FA : Submodule K A) (FB : Submodule K B) (FC : Submodule K C) (FD : Submodule K D)
    (hA : FA = ⊥) (hD : FD = ⊥) (hr : FB ⊓ r.range = FA.map r)
    (hδ : FC ⊓ δ.range = FB.map δ) (hf : FC.map f ≤ FD) : FB ≃ₗ[K] FC := by
  let mapδ := (δ.comp FB.subtype).codRestrict FC fun x => by
    have hx : δ (x : B) ∈ FB.map δ := Submodule.mem_map_of_mem x.property
    rw [← hδ] at hx
    exact hx.1
  refine LinearEquiv.ofBijective mapδ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hzero : δ (x : B) = 0 := congrArg Subtype.val hx
    have hxRange : (x : B) ∈ r.range := by rwa [hrδ, LinearMap.mem_ker]
    have hx' : (x : B) ∈ FB ⊓ r.range := ⟨x.property, hxRange⟩
    rw [hr, hA, Submodule.map_bot, Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  · intro x
    have hfx : f (x : C) ∈ FD := hf (Submodule.mem_map_of_mem x.property)
    rw [hD, Submodule.mem_bot] at hfx
    have hxRange : (x : C) ∈ δ.range := by rwa [hδf, LinearMap.mem_ker]
    have hx : (x : C) ∈ FC ⊓ δ.range := ⟨x.property, hxRange⟩
    rw [hδ] at hx
    obtain ⟨u, hu, he⟩ := hx
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩

section Filtered

variable {K : Type*} [Field K] [Algebra ℚ K] {U X : TopCat.{0}}
variable (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (n : ℤ)

local notation "restrictK" => LinearMap.baseChange K (ModuleCat.Hom.hom (restrictCohomology j hj n))
local notation "connectingK" => LinearMap.baseChange K (ModuleCat.Hom.hom (connectingCohomology j hj n))
local notation "forgetK" => LinearMap.baseChange K (ModuleCat.Hom.hom (forgetSupportCohomology j hj (n + 1)))

variable (ambient : Submodule K (K ⊗[ℚ] rationalSheafCohomology X n (constantRationalSheaf X)))
variable (opened : Submodule K (K ⊗[ℚ] rationalSheafCohomology U n (constantRationalSheaf U)))
variable (supported : Submodule K (K ⊗[ℚ] rationalCohomologyWithSupport j hj (n + 1)))
variable (ambientNext : Submodule K (K ⊗[ℚ] rationalSheafCohomology X (n + 1) (constantRationalSheaf X)))

/-- At a supplied filtration step, the connecting map is an isomorphism
when the adjacent ambient steps vanish. Strictness of restriction and of
the connecting map is imposed on the two indicated steps. For a Hodge
filtration take `K = ℂ` and the supplied complex filtration subspaces. -/
def filteredConnectingEquiv (hAmbient : ambient = ⊥) (hAmbientNext : ambientNext = ⊥)
    (hRestrict : opened ⊓ (restrictK).range = ambient.map restrictK)
    (hConnecting : supported ⊓ (connectingK).range = opened.map connectingK)
    (hForget : supported.map forgetK ≤ ambientNext) : opened ≃ₗ[K] supported :=
  filteredExactConnectingEquiv restrictK connectingK forgetK
    (baseChange_range_eq_ker K _ _ (exact_restrict_connecting j hj n).moduleCat_range_eq_ker)
    (baseChange_range_eq_ker K _ _ (exact_connecting_forgetSupport j hj n).moduleCat_range_eq_ker)
    ambient opened supported ambientNext hAmbient hAmbientNext hRestrict hConnecting hForget

@[simp] theorem filteredConnectingEquiv_apply (hAmbient : ambient = ⊥) (hAmbientNext : ambientNext = ⊥)
    (hRestrict : opened ⊓ (restrictK).range = ambient.map restrictK)
    (hConnecting : supported ⊓ (connectingK).range = opened.map connectingK)
    (hForget : supported.map forgetK ≤ ambientNext) (a : opened) :
    (filteredConnectingEquiv j hj n ambient opened supported ambientNext
      hAmbient hAmbientNext hRestrict hConnecting hForget a :
        K ⊗[ℚ] rationalCohomologyWithSupport j hj (n + 1)) = (connectingK) a := rfl

end Filtered

#print axioms openPushforward_preservesInjectiveObjects
#print axioms derivedSections_openPushforwardIso
#print axioms rationalSectionsRestriction
#print axioms supportHypercohomologyIso
#print axioms exact_forgetSupport_restrict
#print axioms forgetSupport_range_eq_ker_restrict
#print axioms connectingCohomology
#print axioms exact_restrict_connecting
#print axioms exact_connecting_forgetSupport
#print axioms supportLongExactSegment_exact
#print axioms filteredConnectingEquiv
#print axioms filteredConnectingEquiv_apply

end

end Mumford.DerivedOpenSupport

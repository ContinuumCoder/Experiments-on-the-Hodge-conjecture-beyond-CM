import Mumford.DeligneIntersectionNaturality

/-!
# The boundary of the rational Deligne complex

For the isolated-singularity construction, ordinary truncation supplies a
canonical map into the derived extension from the regular locus. In the first
degree above the truncation, its hypercohomology injects and its image is the
kernel of the map to the complementary truncation.
-/

namespace Mumford.DeligneIntersectionComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

noncomputable section

local instance boundaryHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance boundarySheafHasDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance boundaryModuleHasDerivedCategory : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

local instance boundaryPushforwardAdditive {X Y : TopCat.{0}} (j : X ⟶ Y) :
    (rationalSheafPushforward j).Additive where
  map_add := by
    intro A B f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

local instance boundarySectionsRightAdjoint (X : TopCat.{0}) :
    (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).isRightAdjoint

local instance boundarySectionsAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

section RightDerivedBound

variable {C A : Type*} [Category C] [Category A] [Abelian C] [Abelian A]
  [HasDerivedCategory C] [HasDerivedCategory A] [EnoughInjectives C]

/-- A bounded-below right derived additive functor preserves lower cohomological bounds. -/
theorem rightDerivedFunctorPlus_isGE_of_isGE (F : C ⥤ A) [F.Additive]
    (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] : (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨I, hI, ⟨e⟩⟩ := K.exists_injective_nonempty_iso n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let L := F.mapCochainComplexPlus.obj J
  let Q := DerivedCategory.Plus.Q (C := A)
  have : J.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj) n
    infer_instance
  have : L.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj J.obj) n
    infer_instance
  have : (Q.obj L).IsGE n := by
    apply (DerivedCategory.Plus.isGE_ι_obj_iff _ _).mp
    change (DerivedCategory.Q.obj L.obj).IsGE n
    infer_instance
  have h : IsIso (F.rightDerivedFunctorPlusUnit.app J) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))
  let r : Q.obj L ≅ F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso r n

private def homologyOfLowerBoundMapIso (F : C ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    (L : CochainComplex C ℤ) (n : ℤ) [L.IsStrictlyGE n] :
    ((F.mapHomologicalComplex (.up ℤ)).obj L).homology n ≅ F.obj (L.homology n) := by
  let M : CochainComplex A ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  have hL : L.d (n - 1) n = 0 := (L.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _
  have hM : M.d (n - 1) n = 0 := by
    change F.map (L.d (n - 1) n) = 0
    rw [hL, Functor.map_zero]
  let eL := L.isoHomologyπ (n - 1) n (by simp) hL
  let eM := M.isoHomologyπ (n - 1) n (by simp) hM
  let e : M.cycles n ≅ F.obj (L.cycles n) := IsLimit.conePointUniqueUpToIso (M.sc n).cyclesIsKernel
    (KernelFork.mapIsLimit _ (L.sc n).cyclesIsKernel F)
  exact eM.symm ≪≫ e ≪≫ F.mapIso eL

/-- In the lowest cohomological degree, the derived left-exact functor is the
ordinary functor on the cohomology object in that degree. -/
def rightDerivedLowestCohomologyIso (F : C ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] :
    (DerivedCategory.Plus.homologyFunctor A n).obj (F.rightDerivedFunctorPlus.obj K) ≅
    F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  apply Classical.choice
  obtain ⟨I, hI, ⟨e⟩⟩ := K.exists_injective_nonempty_iso n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let M := F.mapCochainComplexPlus.obj J
  let HC := DerivedCategory.Plus.homologyFunctor C n
  let HA := DerivedCategory.Plus.homologyFunctor A n
  have : J.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj) n
    infer_instance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app J) := inferInstanceAs
    (IsIso (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))
  let c : (DerivedCategory.Plus.Q (C := A)).obj M ≅ F.rightDerivedFunctorPlus.obj K :=
    asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact ⟨HA.mapIso c.symm ≪≫ (DerivedCategory.homologyFunctorFactors A n).app M.obj ≪≫
    homologyOfLowerBoundMapIso F J.obj n ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app J.obj ≪≫ HC.mapIso e)⟩

end RightDerivedBound

private abbrev sheafT (X : TopCat.{0}) :=
  DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)

/-- The part of the direct image removed by the Deligne truncation. -/
def deligneBoundaryComplex {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) :
    DerivedCategory.Plus (RationalSheaves X) :=
  ((sheafT X).truncGT ((d : ℤ) - 1)).obj (untruncatedDeligneComplex j)

def deligneToDirectImage {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) :
    deligneComplex j hj d ⟶ untruncatedDeligneComplex j :=
  ((sheafT X).truncLEι ((d : ℤ) - 1)).app (untruncatedDeligneComplex j)

def directImageToDeligneBoundary {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) :
    untruncatedDeligneComplex j ⟶ deligneBoundaryComplex j d :=
  ((sheafT X).truncGTπ ((d : ℤ) - 1)).app (untruncatedDeligneComplex j)

private def deligneTruncationTriangle {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) :
    Triangle (DerivedCategory.Plus (RationalSheaves X)) :=
  ((sheafT X).triangleLEGT ((d : ℤ) - 1)).obj (untruncatedDeligneComplex j)

private theorem deligneTruncationTriangle_distinguished {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) :
    deligneTruncationTriangle j d ∈ distTriang (DerivedCategory.Plus (RationalSheaves X)) :=
  (sheafT X).triangleLEGT_distinguished ((d : ℤ) - 1) (untruncatedDeligneComplex j)

def directImageCohomology {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) : ModuleCat.{0} ℚ :=
  (rationalHypercohomology X n).obj (untruncatedDeligneComplex j)

def deligneBoundaryCohomology {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) (n : ℤ) : ModuleCat.{0} ℚ :=
  (rationalHypercohomology X n).obj (deligneBoundaryComplex j d)

def intersectionToDirectImage {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (n : ℤ) :
    rationalIntersectionCohomology j hj d n ⟶ directImageCohomology j n :=
  (rationalHypercohomology X n).map (deligneToDirectImage j hj d)

def directImageToBoundaryCohomology {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) (n : ℤ) :
    directImageCohomology j n ⟶ deligneBoundaryCohomology j d n :=
  (rationalHypercohomology X n).map (directImageToDeligneBoundary j d)

theorem deligneBoundaryCohomology_isZero {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) (n : ℤ)
    (hn : n < d) : IsZero (deligneBoundaryCohomology j d n) := by
  have : (deligneBoundaryComplex j d).IsGE (d : ℤ) :=
    (sheafT X).isGE_truncGT_obj (untruncatedDeligneComplex j) ((d : ℤ) - 1) d (by omega)
  have : ((derivedRationalGlobalSections X).obj (deligneBoundaryComplex j d)).IsGE (d : ℤ) :=
    rightDerivedFunctorPlus_isGE_of_isGE (rationalGlobalSections X) (deligneBoundaryComplex j d) d
  exact DerivedCategory.Plus.isZero_homology_of_isGE ((derivedRationalGlobalSections X).obj
    (deligneBoundaryComplex j d)) d n hn

/-- The rational point-boundary map has image kernel equal to the image of intersection cohomology. -/
theorem intersectionToDirectImage_exact {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (n : ℤ) :
    (intersectionToDirectImage j hj d n).hom.range = (directImageToBoundaryCohomology j d n).hom.ker := by
  let F := rationalHypercohomology X n
  have : F.IsHomological := inferInstanceAs
    (((rationalGlobalSections X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ n).IsHomological)
  let T := deligneTruncationTriangle j d
  let hT := deligneTruncationTriangle_distinguished j d
  have h := F.map_distinguished_exact T hT
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h

theorem intersectionToDirectImage_injective {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (n : ℤ) (hn : n ≤ d) :
    Function.Injective (intersectionToDirectImage j hj d n).hom := by
  let F := (rationalGlobalSections X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι (C := ModuleCat.{0} ℚ)
  let T := deligneTruncationTriangle j d
  have hT := deligneTruncationTriangle_distinguished j d
  let : F.CommShift ℤ := by dsimp [F]; infer_instance
  have : F.IsTriangulated := by dsimp [F]; infer_instance
  let T' := F.mapTriangle.obj T
  have hT' : T' ∈ distTriang (DerivedCategory (ModuleCat.{0} ℚ)) := F.map_distinguished _ hT
  let δ := DerivedCategory.HomologySequence.δ T' (n - 1) n (by omega)
  have hδ : δ = 0 := (deligneBoundaryCohomology_isZero j d (n - 1) (by omega)).eq_of_src _ _
  have hMono := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T' hT' (n - 1) n
    (by omega)).mpr hδ
  exact (ModuleCat.mono_iff_injective (intersectionToDirectImage j hj d n)).mp hMono

/-- In degrees up to the dimension, intersection cohomology is the actual kernel
of the canonical derived boundary map. -/
def intersectionCohomologyBoundaryKernelEquiv {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (n : ℤ) (hn : n ≤ d) :
    rationalIntersectionCohomology j hj d n ≃ₗ[ℚ] (directImageToBoundaryCohomology j d n).hom.ker := by
  let f := (intersectionToDirectImage j hj d n).hom
  let e := LinearEquiv.ofInjective f (intersectionToDirectImage_injective j hj d n hn)
  exact e.trans (LinearEquiv.ofEq _ _ (intersectionToDirectImage_exact j hj d n))

/-- The first boundary group is the ordinary global sections of its first
nonzero cohomology sheaf. -/
def deligneBoundaryCohomologyLowestIso {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) :
    deligneBoundaryCohomology j d d ≅ (rationalGlobalSections X).obj
      ((DerivedCategory.Plus.homologyFunctor _ d).obj (deligneBoundaryComplex j d)) := by
  have : (deligneBoundaryComplex j d).IsGE (d : ℤ) :=
    (sheafT X).isGE_truncGT_obj (untruncatedDeligneComplex j) ((d : ℤ) - 1) d (by omega)
  exact rightDerivedLowestCohomologyIso (rationalGlobalSections X) (deligneBoundaryComplex j d) d

def rationalStalkFunctor {X : TopCat.{0}} (x : X) : RationalSheaves X ⥤ ModuleCat.{0} ℚ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x

local instance rationalStalkAdditive {X : TopCat.{0}} (x : X) : (rationalStalkFunctor x).Additive := by
  unfold rationalStalkFunctor
  infer_instance

local instance rationalStalkPreservesFiniteLimits {X : TopCat.{0}} (x : X) :
    PreservesFiniteLimits (rationalStalkFunctor x) := by
  change PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x)
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  infer_instance

local instance rationalStalkPreservesFiniteColimits {X : TopCat.{0}} (x : X) :
    PreservesFiniteColimits (rationalStalkFunctor x) := by
  change PreservesFiniteColimits (TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x)
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  infer_instance

/-- The germ at an actual point of the underlying topological space. -/
def rationalGlobalSectionsGerm {X : TopCat.{0}} (A : RationalSheaves X) (x : X) :
    (rationalGlobalSections X).obj A ⟶ (rationalStalkFunctor x).obj A :=
  (rationalGlobalSections_topIso X).hom.app A ≫ A.presheaf.Γgerm x

/-- A global section vanishes when all of its actual germs vanish. -/
theorem rationalGlobalSections_eq_zero_of_germs_eq_zero {X : TopCat.{0}} (A : RationalSheaves X)
    (s : (rationalGlobalSections X).obj A) (hs : ∀ x : X, rationalGlobalSectionsGerm A x s = 0) : s = 0 := by
  let e := (rationalGlobalSections_topIso X).app A
  have he := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  apply he
  have hg (x : X) (hx : x ∈ (⊤ : Opens X)) :
      A.presheaf.germ ⊤ x hx (e.hom s) = A.presheaf.germ ⊤ x hx (e.hom 0) := by
    let g := (A.presheaf.germ ⊤ x hx).hom
    let f := e.hom.hom
    change g (f s) = g (f 0)
    exact (hs x).trans ((congrArg g f.map_zero).trans g.map_zero).symm
  exact TopCat.Presheaf.section_ext A ⊤ _ _ hg

private def stalkOfPushforwardIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsInducing j) (x : U) :
    rationalSheafPushforward j ⋙ rationalStalkFunctor (j x) ≅ rationalStalkFunctor x := by
  refine NatIso.ofComponents (fun A => ?_) ?_
  · let f : (rationalSheafPushforward j ⋙ rationalStalkFunctor (j x)).obj A ⟶
      (rationalStalkFunctor x).obj A := A.presheaf.stalkPushforward _ j x
    have : IsIso f := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := ModuleCat.{0} ℚ) hj A.presheaf x
    exact asIso f
  · intro A B f
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    let p := TopCat.Presheaf.pushforward (ModuleCat.{0} ℚ) j
    let sx := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (j x)
    let su := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x
    let U' := (Opens.map j).obj V
    let a := (p.obj A.presheaf).germ V (j x) hV
    let b := (p.obj B.presheaf).germ V (j x) hV
    let a' := A.presheaf.germ U' x hV
    let b' := B.presheaf.germ U' x hV
    let pA := A.presheaf.stalkPushforward (ModuleCat.{0} ℚ) j x
    let pB := B.presheaf.stalkPushforward (ModuleCat.{0} ℚ) j x
    let fX := sx.map (p.map f.1)
    let fU := su.map f.1
    let m := f.1.app (Opposite.op U')
    have h₁ : a ≫ fX = m ≫ b := TopCat.Presheaf.stalkFunctor_map_germ V (j x) hV (p.map f.1)
    have h₂ : b ≫ pB = b' := TopCat.Presheaf.stalkPushforward_germ _ j B.presheaf V x hV
    have h₃ : a ≫ pA = a' := TopCat.Presheaf.stalkPushforward_germ _ j A.presheaf V x hV
    have h₄ : a' ≫ fU = m ≫ b' := TopCat.Presheaf.stalkFunctor_map_germ U' x hV f.1
    change a ≫ fX ≫ pB = a ≫ pA ≫ fU
    have hl : a ≫ fX ≫ pB = m ≫ b' := (Category.assoc a fX pB).symm.trans
      ((congrArg (· ≫ pB) h₁).trans ((Category.assoc m b pB).trans (congrArg (m ≫ ·) h₂)))
    have hr : a ≫ pA ≫ fU = m ≫ b' := (Category.assoc a pA fU).symm.trans
      ((congrArg (· ≫ fU) h₃).trans h₄)
    exact hl.trans hr.symm

private def exactHomologyIso {C A : Type*} [Category C] [Category A] [Abelian C] [Abelian A]
    (F : C ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).homology n ≅ F.obj (K.homology n) := by
  have : F.PreservesHomology := by infer_instance
  exact (K.sc n).mapHomologyIso F

/-- Positive direct-image cohomology sheaves have zero stalk over the open locus. -/
theorem positiveDirectImageStalk_isZero {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsInducing j) (x : U) (n : ℤ) (hn : 0 < n) :
    IsZero ((rationalStalkFunctor (j x)).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj (untruncatedDeligneComplex j))) := by
  let K := constantRationalComplex U
  have : K.IsGE 0 := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf U)).IsGE 0)
  obtain ⟨I, _, ⟨e⟩⟩ := K.exists_injective_nonempty_iso 0
  let J := (InjectiveObject.ι (RationalSheaves U)).mapCochainComplexPlus.obj I
  let P := rationalSheafPushforward j
  let Q := DerivedCategory.Plus.Q (C := RationalSheaves X)
  let L : CochainComplex (RationalSheaves X) ℤ := (P.mapCochainComplexPlus.obj J).obj
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n
  let G := DerivedCategory.Plus.homologyFunctor (RationalSheaves U) n
  let sX := rationalStalkFunctor (j x)
  let sU := rationalStalkFunctor x
  have : IsIso (P.rightDerivedFunctorPlusUnit.app J) :=
    inferInstanceAs (IsIso (P.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι (RationalSheaves U)).mapCochainComplexPlus.obj I)))
  let c : Q.obj (P.mapCochainComplexPlus.obj J) ≅ untruncatedDeligneComplex j :=
    asIso (P.rightDerivedFunctorPlusUnit.app J) ≪≫ P.rightDerivedFunctorPlus.mapIso e
  let stalkComparison := NatIso.mapHomologicalComplex (stalkOfPushforwardIso j hj x) (.up ℤ)
  let p : ((sX.mapHomologicalComplex (.up ℤ)).obj L) ≅ ((sU.mapHomologicalComplex (.up ℤ)).obj J.obj) :=
    stalkComparison.app J.obj
  let r := sX.mapIso (H.mapIso c.symm ≪≫ (DerivedCategory.homologyFunctorFactors _ n).app L) ≪≫
    (exactHomologyIso sX L n).symm ≪≫ (HomologicalComplex.homologyFunctor _ (.up ℤ) n).mapIso p ≪≫
    exactHomologyIso sU J.obj n ≪≫ sU.mapIso
      ((DerivedCategory.homologyFunctorFactors _ n).symm.app J.obj ≪≫ G.mapIso e)
  have : K.IsLE 0 := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf U)).IsLE 0)
  exact (sU.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE K 0 n hn)).of_iso r

def lowerTruncationCohomologySheafIso (X : TopCat.{0}) (K : DerivedCategory.Plus (RationalSheaves X))
    (n : ℤ) : (DerivedCategory.Plus.homologyFunctor _ n).obj K ≅
    (DerivedCategory.Plus.homologyFunctor _ n).obj (((sheafT X).truncGT (n - 1)).obj K) := by
  let T := ((sheafT X).triangleLEGT (n - 1)).obj K
  let F := DerivedCategory.Plus.ι (C := RationalSheaves X)
  let T' := F.mapTriangle.obj T
  have hT' : T' ∈ distTriang (DerivedCategory (RationalSheaves X)) :=
    F.map_distinguished _ ((sheafT X).triangleLEGT_distinguished (n - 1) K)
  let H := DerivedCategory.homologyFunctor (RationalSheaves X) n
  let f : (DerivedCategory.Plus.homologyFunctor _ n).obj K ⟶
      (DerivedCategory.Plus.homologyFunctor _ n).obj (((sheafT X).truncGT (n - 1)).obj K) := H.map T'.mor₂
  let A := ((sheafT X).truncLE (n - 1)).obj K
  have : A.IsLE (n - 1) := inferInstanceAs ((((sheafT X).truncLE (n - 1)).obj K).IsLE (n - 1))
  have h₀ := DerivedCategory.Plus.isZero_homology_of_isLE A (n - 1) n (by omega)
  have h₁ := DerivedCategory.Plus.isZero_homology_of_isLE A (n - 1) (n + 1) (by omega)
  have : Mono f := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T' hT' n).mpr
    (h₀.eq_of_src _ _)
  have : Epi f := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T' hT' n
    (n + 1) rfl).mpr (h₁.eq_of_tgt _ _)
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

def deligneBoundaryPoint {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) (x : X) : ModuleCat.{0} ℚ :=
  (rationalStalkFunctor x).obj ((DerivedCategory.Plus.homologyFunctor _ d).obj (deligneBoundaryComplex j d))

theorem deligneBoundaryPoint_isZero_over_open {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsInducing j) (d : ℕ) (hd : 0 < d) (x : U) :
    IsZero (deligneBoundaryPoint j d (j x)) := by
  have h := positiveDirectImageStalk_isZero j hj x d (by exact_mod_cast hd)
  exact h.of_iso ((rationalStalkFunctor (j x)).mapIso
    (lowerTruncationCohomologySheafIso X (untruncatedDeligneComplex j) d)).symm

/-- The edge map from derived global sections to global sections of the
cohomology sheaf, obtained by lower truncation at the specified degree. -/
def hypercohomologyToCohomologySheaf (X : TopCat.{0}) (K : DerivedCategory.Plus (RationalSheaves X))
    (n : ℤ) : (rationalHypercohomology X n).obj K ⟶ (rationalGlobalSections X).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj K) := by
  let T := ((sheafT X).truncGT (n - 1)).obj K
  have : T.IsGE n := (sheafT X).isGE_truncGT_obj K (n - 1) n (by omega)
  exact (rationalHypercohomology X n).map (((sheafT X).truncGTπ (n - 1)).app K) ≫
    (rightDerivedLowestCohomologyIso (rationalGlobalSections X) T n).hom ≫
    (rationalGlobalSections X).map (lowerTruncationCohomologySheafIso X K n).inv

def deligneBoundaryPointGerm {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ) (x : X) :
    deligneBoundaryCohomology j d d ⟶ deligneBoundaryPoint j d x :=
  (deligneBoundaryCohomologyLowestIso j d).hom ≫ rationalGlobalSectionsGerm _ x

def directImageToBoundaryPoints {U X : TopCat.{0}} (j : U ⟶ X) (d : ℕ)
    {ι : Type} (p : ι → X) : directImageCohomology j d →ₗ[ℚ] ((i : ι) → deligneBoundaryPoint j d (p i)) :=
  LinearMap.pi fun i => (directImageToBoundaryCohomology j d d ≫ deligneBoundaryPointGerm j d (p i)).hom

/-- For an inducing map whose image omits only the listed points, the
canonical intersection image is the joint kernel of the actual stalk maps. -/
theorem intersectionToDirectImage_exact_pointRestrictions {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (hd : 0 < d)
    {ι : Type} (p : ι → X) (hc : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range p) :
    (intersectionToDirectImage j hj d d).hom.range = (directImageToBoundaryPoints j d p).ker := by
  rw [intersectionToDirectImage_exact j hj d d]
  let f := (directImageToBoundaryCohomology j d d).hom
  let e := deligneBoundaryCohomologyLowestIso j d
  let A := (DerivedCategory.Plus.homologyFunctor _ d).obj (deligneBoundaryComplex j d)
  ext x
  constructor
  · intro hx
    have hfx : f x = 0 := hx
    change (fun i => (rationalGlobalSectionsGerm A (p i)).hom (e.hom.hom (f x))) = 0
    ext i
    simp only [hfx, map_zero, Pi.zero_apply]
  · intro hx
    have hGerm : ∀ i, (rationalGlobalSectionsGerm A (p i)).hom (e.hom.hom (f x)) = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hx) i
    have he₀ : e.hom.hom (f x) = 0 := by
      apply rationalGlobalSections_eq_zero_of_germs_eq_zero A
      intro y
      rcases hc y with ⟨u, rfl⟩ | ⟨i, rfl⟩
      · let g := rationalGlobalSectionsGerm A (j u)
        have hg : g = 0 := (deligneBoundaryPoint_isZero_over_open j hj.isInducing d hd u).eq_of_tgt _ _
        exact congrArg (fun m => m.hom (e.hom.hom (f x))) hg
      · exact hGerm i
    exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance (he₀.trans e.hom.hom.map_zero.symm)

/-- The rational first boundary is a pointwise kernel in the Deligne
construction. -/
def intersectionCohomologyPointKernelEquiv {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (d : ℕ) (hd : 0 < d)
    {ι : Type} (p : ι → X) (hc : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range p) :
    rationalIntersectionCohomology j hj d d ≃ₗ[ℚ] (directImageToBoundaryPoints j d p).ker :=
  (LinearEquiv.ofInjective (intersectionToDirectImage j hj d d).hom
    (intersectionToDirectImage_injective j hj d d le_rfl)).trans
    (LinearEquiv.ofEq _ _ (intersectionToDirectImage_exact_pointRestrictions j hj d hd p hc))

end

end Mumford.DeligneIntersectionComplex

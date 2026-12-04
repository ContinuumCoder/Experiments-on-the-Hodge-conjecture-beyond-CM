import Mumford.AmbientSupportTruncation

/-!
# Restriction from a compact curve and the puncture boundary

For the genuine rational localization triangle, a degree-zero comparison
forces the support complex into degrees at least two. In this situation
the image of the compact first cohomology is detected by the collection
of native boundary stalks. This construction does not presuppose a
weight filtration on the open curve.
-/

namespace Mumford.CurveCompactImage

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance (X : TopCat.{0}) (n : ℤ) : (rationalHypercohomology X n).Additive := by
  change ((rationalGlobalSections X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Coeff n).Additive
  infer_instance

local instance {U X : TopCat.{0}} (j : U ⟶ X) : (rationalSheafPushforward j).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    rfl

private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n

private theorem mapHomology_isIso_at_lowerBound {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {K L : CochainComplex C ℤ} (a : K ⟶ L) (n : ℤ)
    [K.IsStrictlyGE n] [L.IsStrictlyGE n] [QuasiIso a] :
    IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map a) n) := by
  let A := K.sc n
  let B := L.sc n
  let φ := (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map a
  have ha : A.f = 0 := by
    change K.d ((ComplexShape.up ℤ).prev n) n = 0
    rw [CochainComplex.prev]
    exact (K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _
  have hb : B.f = 0 := by
    change L.d ((ComplexShape.up ℤ).prev n) n = 0
    rw [CochainComplex.prev]
    exact (L.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _
  let : F.PreservesLeftHomologyOf A := F.preservesLeftHomology_of_zero_f A ha
  let : F.PreservesLeftHomologyOf B := F.preservesLeftHomology_of_zero_f B hb
  have hφ : IsIso (ShortComplex.homologyMap φ) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap a n))
  let e := A.mapHomologyIso F
  let e' := B.mapHomologyIso F
  have h := ShortComplex.mapHomologyIso_hom_naturality φ F
  change IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ))
  rw [← isIso_comp_right_iff _ e'.hom, h]
  exact inferInstanceAs (IsIso (e.hom ≫ F.map (ShortComplex.homologyMap φ)))

/-- In the first possible cohomological degree a left exact functor's
derived unit on the actual complex is an isomorphism. -/
theorem derivedUnit_isIso_at_lowerBound {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex.Plus C) (n : ℤ) [K.obj.IsStrictlyGE n] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K)) := by
  obtain ⟨L, hL, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hstr : J.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj) n
    infer_instance
  let Q := DerivedCategory.Plus.Q (C := C)
  let Q' := DerivedCategory.Plus.Q (C := D)
  let P := F.mapCochainComplexPlus
  let R := F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D n
  let u := F.rightDerivedFunctorPlusUnit
  have haq : QuasiIso a.hom := ha
  have hai : IsIso (Q.map a) := Localization.inverts Q (CochainComplex.Plus.quasiIso C) a ha
  have hu : IsIso (u.app J) := by dsimp [u, J]; infer_instance
  let β := (F.mapHomologicalComplex (.up ℤ)).map a.hom
  have hb := mapHomology_isIso_at_lowerBound F a.hom n
  have hH : IsIso (H.map (Q'.map (P.map a))) := by
    change IsIso ((DerivedCategory.homologyFunctor D n).map (DerivedCategory.Q.map β))
    exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors D n) β).2 hb
  have e := congrArg H.map (u.naturality a)
  change H.map (Q'.map (P.map a) ≫ u.app J) = H.map (u.app K ≫ R.map (Q.map a)) at e
  rw [H.map_comp, H.map_comp] at e
  change IsIso (H.map (u.app K))
  rw [← isIso_comp_right_iff _ (H.map (R.map (Q.map a))), ← e]
  infer_instance

/-- An isomorphism of the ordinary constant-sheaf restrictions gives an
isomorphism on degree zero of the actual derived restriction. -/
theorem derivedRestriction_degreeZero_isIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (h : IsIso (constantSheafRestriction j)) :
    IsIso ((H X 0).map (openSupportSheafTriangle j).triangle.mor₂) := by
  let F := rationalSheafPushforward j
  let A := constantRationalSheaf U
  let K : CochainComplex.Plus (RationalSheaves U) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj A, ⟨0, inferInstance⟩⟩
  let L : CochainComplex.Plus (RationalSheaves X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (F.obj A), ⟨0, inferInstance⟩⟩
  let e : F.mapCochainComplexPlus.obj K ≅ L :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  let : hj.functor.IsContinuous (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) :=
    Topology.IsOpenEmbedding.functor_isContinuous hj
  let adj : hj.sheafPullback Coeff ⊣ F :=
    hj.isOpenMap.adjunction.sheafPushforwardContinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X)
  let : F.IsRightAdjoint := adj.isRightAdjoint
  let : K.obj.IsStrictlyGE (0 : ℤ) := by dsimp [K]; infer_instance
  have hUnit := derivedUnit_isIso_at_lowerBound F K 0
  let α := (DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0).map (constantSheafRestriction j)
  let β := (DerivedCategory.Plus.Q.mapIso e).inv
  change IsIso ((H X 0).map (α ≫ β ≫ F.rightDerivedFunctorPlusUnit.app K))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- If the actual restriction induces an isomorphism in degree zero,
the associated rational support complex starts in degree two. -/
theorem support_isGE_two_of_degreeZeroIso {U X : TopCat.{0}} (j : U ⟶ X)
    (h₀ : IsIso ((H X 0).map (openSupportSheafTriangle j).triangle.mor₂)) :
    (rationalSupportSheafComplex j).IsGE 2 := by
  let : (constantRationalComplex U).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf U)).IsGE 0)
  let : (constantRationalComplex X).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsGE 0)
  let : (constantRationalComplex X).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsLE 0)
  let F := DerivedCategory.Plus.ι (C := RationalSheaves X)
  let T := F.mapTriangle.obj (openSupportSheafTriangle j).triangle
  have hT : T ∈ distTriang _ := F.map_distinguished _ (openSupportSheafTriangle j).distinguished
  let B := untruncatedDeligneComplex j
  have hB : B.IsGE 0 := rightDerivedFunctorPlus_isGE_of_isGE
    (rationalSheafPushforward j) (constantRationalComplex U) 0
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  intro p hp
  change IsZero ((DerivedCategory.homologyFunctor (RationalSheaves X) p).obj T.obj₁)
  let T₁ := DerivedCategory.HomologySequence.exact₁ T hT (p - 1) p (by omega)
  apply T₁.isZero_X₂
  · by_cases he : p = 1
    · subst p
      have : IsIso ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₂) := h₀
      change DerivedCategory.HomologySequence.δ T (1 - 1) 1 (by decide) = 0
      have e := DerivedCategory.HomologySequence.comp_δ T hT 0 1 (by decide)
      exact (cancel_epi ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₂)).mp
        (e.trans (by simp))
    · have hZ := DerivedCategory.Plus.isZero_homology_of_isGE B 0 (p - 1) (by omega)
      exact hZ.eq_of_src _ _
  · by_cases he : p = 0
    · subst p
      have : IsIso ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₂) := h₀
      have hz : ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₁) ≫
          ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₂) = 0 := by
        rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]
      exact (cancel_mono ((DerivedCategory.homologyFunctor (RationalSheaves X) 0).map T.mor₂)).mp
        (hz.trans (by simp))
    · have hA : IsZero ((H X p).obj (constantRationalComplex X)) := by
        rcases lt_or_gt_of_ne he with h | h
        · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 p h
        · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 p h
      exact hA.eq_of_tgt _ _

/-- The boundary on a first cohomology class to the actual complement
stalks at the punctures. -/
def punctureBoundary {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
    {ι : Type} (p : ι → X) :
    rationalSheafCohomology U 1 (constantRationalSheaf U) →ₗ[ℚ]
      (∀ a, ambientComplementPoint j 2 (p a)) :=
  (LinearMap.pi fun a => (supportCohomologyToAmbientPoint j hj 2 (by decide) (p a)).hom).comp
    (connectingCohomology j hj 1).hom

/-- The compact restriction image consists precisely of classes with
zero boundary at every puncture, provided that the degree-zero
comparison has no defect. -/
theorem compactRestriction_range_eq_punctureKernel {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) {ι : Type} (p : ι → X)
    (hp : ∀ x, x ∉ Set.range p → x ∈ Set.range j)
    (h₀ : IsIso ((H X 0).map (openSupportSheafTriangle j).triangle.mor₂)) :
    (restrictCohomology j hj 1).hom.range = (punctureBoundary j hj p).ker := by
  let d := (connectingCohomology j hj 1).hom
  let e := LinearMap.pi fun a => (supportCohomologyToAmbientPoint j hj 2 (by decide) (p a)).hom
  let : (rationalSupportSheafComplex j).IsGE 2 := support_isGE_two_of_degreeZeroIso j h₀
  have hZ : IsZero (rationalSupportTruncation j 2) := by
    exact (DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).isZero_truncLE_obj_of_isGE
      1 2 (by decide) (rationalSupportSheafComplex j)
  have he : e.ker = ⊥ := by
    have hs := (rationalHypercohomology X 2).map_isZero hZ
    have hx := supportTruncationInclusion_range_eq_pointKernel j hj 2 (by decide) p (fun x h => by
      obtain ⟨z, rfl⟩ := hp x h
      exact ambientComplementPoint_isZero_over_open j hj 2 (by decide) z)
    have hι : supportTruncationInclusion j hj 2 = 0 := hs.eq_of_src _ _
    change (supportTruncationInclusion j hj 2).hom.range = e.ker at hx
    simpa only [hι, ModuleCat.hom_zero, LinearMap.range_zero] using hx.symm
  have hi : Function.Injective e := LinearMap.ker_eq_bot.mp he
  change _ = (e.comp d).ker
  rw [(exact_restrict_connecting j hj 1).moduleCat_range_eq_ker]
  ext x
  exact (map_eq_zero_iff e hi).symm

#print axioms derivedUnit_isIso_at_lowerBound
#print axioms derivedRestriction_degreeZero_isIso
#print axioms support_isGE_two_of_degreeZeroIso
#print axioms compactRestriction_range_eq_punctureKernel

end

end Mumford.CurveCompactImage

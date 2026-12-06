import MumfordUpstream.CyclicGaussianNativeOverlap
import MumfordUpstream.CubicProjectiveExteriorSections
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SectionOverlap

/-! The first Gaussian eigenform is a section of the actual algebraic one-form sheaf. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev gaussianGlobalOver := compactPeriodOver .gaussian p hp
private abbrev gaussianGlobalScheme := compactPeriodCurve .gaussian p hp

private def chartAlgebra : Bool → CommAlgCat ℂ
  | false => CommAlgCat.of ℂ (GaussianAffineRing p)
  | true => CommAlgCat.of ℂ (ReciprocalOpenRing .gaussian p)

private def chartInclusion (i : Bool) : affineComplexTest (chartAlgebra p i) ⟶ gaussianGlobalOver p hp := by
  cases i
  · exact Over.homMk (compactGaussianAffineOpen p hp) (compactGaussianAffineOpen_over_base p hp)
  · exact Over.homMk (compactPeriodReciprocalOpen .gaussian p hp) (compactPeriodReciprocalOpen_over_base .gaussian p hp)

local instance chartInclusion_isOpen (i : Bool) : IsOpenImmersion (chartInclusion p hp i).left := by
  cases i
  · exact compactGaussianAffineOpen_isOpenImmersion p hp
  · exact compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp

def gaussianFirstDifferentialOpen (i : Bool) : (gaussianGlobalScheme p hp).Opens :=
  (chartInclusion p hp i).left.opensRange

private theorem chartOpen_isAffine (i : Bool) : IsAffineOpen (gaussianFirstDifferentialOpen p hp i) := by
  let j := (chartInclusion p hp i).left
  have h := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion j).mpr
    (isAffineOpen_top (Spec (.of (chartAlgebra p i))))
  rw [Scheme.Hom.image_top_eq_opensRange] at h
  exact h

abbrev gaussianFirstDifferentialSectionAlgebra (i : Bool) :=
  schemeComplexPoints.affineOpenAlgebra (gaussianGlobalOver p hp) (gaussianFirstDifferentialOpen p hp i)

private def chartSectionInclusion (i : Bool) : affineComplexTest (gaussianFirstDifferentialSectionAlgebra p hp i) ⟶ gaussianGlobalOver p hp :=
  schemeComplexPoints.affineOpenSchemeMap _ _ (chartOpen_isAffine p hp i)

private theorem chartSectionInclusion_range (i : Bool) :
    Set.range (chartSectionInclusion p hp i).left = Set.range (chartInclusion p hp i).left := by
  change Set.range (chartOpen_isAffine p hp i).fromSpec = _
  rw [(chartOpen_isAffine p hp i).range_fromSpec]
  rfl

private def sectionThroughChart (i : Bool) : affineComplexTest (gaussianFirstDifferentialSectionAlgebra p hp i) ⟶
    affineComplexTest (chartAlgebra p i) := by
  let j := IsOpenImmersion.lift (chartInclusion p hp i).left (chartSectionInclusion p hp i).left
    (le_of_eq (chartSectionInclusion_range p hp i))
  refine Over.homMk j ?_
  rw [← (chartInclusion p hp i).w, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact (chartSectionInclusion p hp i).w

private theorem sectionThroughChart_comp (i : Bool) :
    sectionThroughChart p hp i ≫ chartInclusion p hp i = chartSectionInclusion p hp i := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

private def chartSectionMap (i : Bool) : chartAlgebra p i →ₐ[ℂ] gaussianFirstDifferentialSectionAlgebra p hp i :=
  (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ
    (chartAlgebra p i) (gaussianFirstDifferentialSectionAlgebra p hp i)).symm (sectionThroughChart p hp i)

private theorem chartSectionMap_comp_scheme (i : Bool) :
    Spec.map (CommRingCat.ofHom (chartSectionMap p hp i).toRingHom) ≫ (chartInclusion p hp i).left =
      (chartOpen_isAffine p hp i).fromSpec := by
  have h0 :=
    (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ (chartAlgebra p i)
      (gaussianFirstDifferentialSectionAlgebra p hp i)).apply_symm_apply (sectionThroughChart p hp i)
  rw [show Spec.map (CommRingCat.ofHom (chartSectionMap p hp i).toRingHom) =
    (sectionThroughChart p hp i).left from congrArg (fun f => f.left) h0]
  exact congrArg (fun f => f.left) (sectionThroughChart_comp p hp i)

private def chartForm (i : Bool) : Ω[chartAlgebra p i⁄ℂ] := by
  cases i
  · exact gaussianFiniteFirstEigenform p hp
  · exact reciprocalFirstEigenform .gaussian p

private def chartOverlapMap (i : Bool) : chartAlgebra p i →ₐ[ℂ] gaussianOverlapAlgebra p hp := by
  cases i
  · exact gaussianFiniteOverlapRestriction p hp
  · exact gaussianReciprocalOverlapRestriction p hp

private theorem chartOverlapMap_comp_scheme (i : Bool) :
    Spec.map (CommRingCat.ofHom (chartOverlapMap p hp i).toRingHom) ≫ (chartInclusion p hp i).left =
      (gaussianChartOverlap_isAffineOpen p hp).fromSpec := by
  cases i
  · exact gaussianFiniteOverlapRestriction_comp_scheme p hp
  · exact gaussianReciprocalOverlapRestriction_comp_scheme p hp

theorem gaussianFirstDifferentialOpen_overlap_le (i : Bool) :
    gaussianChartOverlap p hp ≤ gaussianFirstDifferentialOpen p hp i := by
  cases i
  · exact inf_le_left
  · exact inf_le_right

abbrev gaussianFirstDifferentialOverlapRestriction (i : Bool) :=
  (sectionAlgebras ℂ (gaussianGlobalOver p hp)).map (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp i)).op

private theorem chartSectionMap_comp_overlap (i : Bool) :
    (gaussianFirstDifferentialOverlapRestriction p hp i).hom.comp (chartSectionMap p hp i) =
      chartOverlapMap p hp i := by
  let f := (chartInclusion p hp i).left
  have h :
      Spec.map (CommRingCat.ofHom ((gaussianFirstDifferentialOverlapRestriction p hp i).hom.toRingHom.comp
        (chartSectionMap p hp i).toRingHom)) ≫ f =
          (gaussianChartOverlap_isAffineOpen p hp).fromSpec := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, chartSectionMap_comp_scheme]
    exact (chartOpen_isAffine p hp i).map_fromSpec (gaussianChartOverlap_isAffineOpen p hp)
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp i)).op
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono f).mp
    (h.trans (chartOverlapMap_comp_scheme p hp i).symm)))
  apply AlgHom.ext
  intro x
  exact RingHom.congr_fun he x

/-- The first Gaussian form in the coordinate algebra of each actual affine open. -/
def gaussianLocalKaehlerFirstForm (i : Bool) :
    Ω[gaussianFirstDifferentialSectionAlgebra p hp i⁄ℂ] :=
  kaehlerChartPullback (chartSectionMap p hp i) (chartForm p hp i)

theorem gaussianLocalKaehlerFirstForm_restrict (i : Bool) :
    kaehlerChartPullback (gaussianFirstDifferentialOverlapRestriction p hp i).hom
        (gaussianLocalKaehlerFirstForm p hp i) =
      kaehlerChartPullback (chartOverlapMap p hp i) (chartForm p hp i) := by
  rw [gaussianLocalKaehlerFirstForm, ← kaehlerChartPullback_comp, chartSectionMap_comp_overlap]

/-- The two first forms agree after restriction in the Kähler module of the actual intersection. -/
theorem gaussianLocalKaehlerFirstForms_agree :
    kaehlerChartPullback (gaussianFirstDifferentialOverlapRestriction p hp false).hom
        (gaussianLocalKaehlerFirstForm p hp false) =
      kaehlerChartPullback (gaussianFirstDifferentialOverlapRestriction p hp true).hom
        (gaussianLocalKaehlerFirstForm p hp true) := by
  rw [gaussianLocalKaehlerFirstForm_restrict, gaussianLocalKaehlerFirstForm_restrict]
  exact gaussianFirstEigenforms_agree_on_overlap p hp

private def localRawForm (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (gaussianGlobalOver p hp) 1).obj
      (op (gaussianFirstDifferentialOpen p hp i)) := by
  change ⋀[gaussianFirstDifferentialSectionAlgebra p hp i]^1 Ω[gaussianFirstDifferentialSectionAlgebra p hp i⁄ℂ]
  exact exteriorPower.ιMulti (gaussianFirstDifferentialSectionAlgebra p hp i) 1
    (fun _ => gaussianLocalKaehlerFirstForm p hp i)

/-- The actual section of the sheaf of one-forms on the selected chart. -/
def gaussianLocalFirstForm (i : Bool) :
    Γ(Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1,
      gaussianFirstDifferentialOpen p hp i) :=
  nativeExteriorSection (gaussianGlobalOver p hp) 1 _ (localRawForm p hp i)

private def overlapRawForm (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (gaussianGlobalOver p hp) 1).obj
      (op (gaussianChartOverlap p hp)) := by
  change ⋀[gaussianOverlapAlgebra p hp]^1 Ω[gaussianOverlapAlgebra p hp⁄ℂ]
  exact exteriorPower.ιMulti (gaussianOverlapAlgebra p hp) 1
    (fun _ => kaehlerChartPullback (chartOverlapMap p hp i) (chartForm p hp i))

private theorem localForm_res_overlap (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp i)).op (gaussianLocalFirstForm p hp i) =
      nativeExteriorSection (gaussianGlobalOver p hp) 1 _ (overlapRawForm p hp i) := by
  rw [gaussianLocalFirstForm, nativeExteriorSection_restrict]
  congr 1
  change formsMap (gaussianFirstDifferentialOverlapRestriction p hp i) 1 (localRawForm p hp i) = _
  have hmap := formsMap_mk (gaussianFirstDifferentialOverlapRestriction p hp i) 1
    (fun _ => gaussianLocalKaehlerFirstForm p hp i)
  refine hmap.trans ?_
  apply congrArg (fun v : Fin 1 → Ω[gaussianOverlapAlgebra p hp⁄ℂ] =>
    exteriorPower.ιMulti (gaussianOverlapAlgebra p hp) 1 v)
  funext a
  exact gaussianLocalKaehlerFirstForm_restrict p hp i

private theorem overlapRawForms_agree : overlapRawForm p hp false = overlapRawForm p hp true := by
  unfold overlapRawForm
  exact congrArg (fun ω : Ω[gaussianOverlapAlgebra p hp⁄ℂ] =>
    exteriorPower.ιMulti (gaussianOverlapAlgebra p hp) 1 (fun _ => ω))
    (gaussianFirstEigenforms_agree_on_overlap p hp)

private def chartPairOverlap (i j : Bool) : (gaussianGlobalScheme p hp).Opens :=
  if i = j then gaussianFirstDifferentialOpen p hp i else gaussianChartOverlap p hp

private theorem chartPairOverlap_le_left (i j : Bool) :
    chartPairOverlap p hp i j ≤ gaussianFirstDifferentialOpen p hp i := by
  by_cases h : i = j
  · simp [chartPairOverlap,h]
  · simpa [chartPairOverlap,h] using gaussianFirstDifferentialOpen_overlap_le p hp i

private theorem chartPairOverlap_le_right (i j : Bool) :
    chartPairOverlap p hp i j ≤ gaussianFirstDifferentialOpen p hp j := by
  by_cases h : i = j
  · subst j
    simp [chartPairOverlap]
  · simpa [chartPairOverlap,h] using gaussianFirstDifferentialOpen_overlap_le p hp j

private theorem chartPairOverlap_eq (i j : Bool) :
    chartPairOverlap p hp i j =
      gaussianFirstDifferentialOpen p hp i ⊓ gaussianFirstDifferentialOpen p hp j := by
  cases i <;> cases j <;> simp [chartPairOverlap, gaussianChartOverlap,
    gaussianFirstDifferentialOpen, chartInclusion, inf_comm]

private theorem gaussianLocalFirstForm_compatible (i j : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (chartPairOverlap_le_left p hp i j)).op (gaussianLocalFirstForm p hp i) =
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (chartPairOverlap_le_right p hp i j)).op (gaussianLocalFirstForm p hp j) := by
  cases i <;> cases j
  · rfl
  · change (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp false)).op (gaussianLocalFirstForm p hp false) =
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp true)).op (gaussianLocalFirstForm p hp true)
    rw [localForm_res_overlap, localForm_res_overlap, overlapRawForms_agree]
  · change (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp true)).op (gaussianLocalFirstForm p hp true) =
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1).presheaf.map
      (homOfLE (gaussianFirstDifferentialOpen_overlap_le p hp false)).op (gaussianLocalFirstForm p hp false)
    rw [localForm_res_overlap, localForm_res_overlap, overlapRawForms_agree]
  · rfl

private theorem gaussianFirstDifferentialOpen_covers (x : gaussianGlobalScheme p hp) :
    ∃ i, x ∈ gaussianFirstDifferentialOpen p hp i := by
  rcases compactPeriod_finiteReciprocal_covers .gaussian p hp (compactGaussianAffineOpen p hp)
    (compactGaussianAffineOpen_range p hp) x with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The finite and reciprocal forms glue to an actual global section of the algebraic one-form sheaf. -/
theorem gaussianGlobalFirstForm_exists :
    ∃ s : Line.Bundles.structureModule (gaussianGlobalScheme p hp) ⟶
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1,
      ∀ i, s.app (gaussianFirstDifferentialOpen p hp i)
          (1 : Γ(gaussianGlobalScheme p hp, gaussianFirstDifferentialOpen p hp i)) = gaussianLocalFirstForm p hp i :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := gaussianGlobalScheme p hp)
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1)
    (gaussianFirstDifferentialOpen p hp) (gaussianFirstDifferentialOpen_covers p hp)
    (chartPairOverlap p hp) (chartPairOverlap_le_left p hp) (chartPairOverlap_le_right p hp)
    (chartPairOverlap_eq p hp) (gaussianLocalFirstForm p hp) (gaussianLocalFirstForm_compatible p hp)).exists

private abbrev GaussianFunctionField := CurveField .gaussian p
private abbrev gaussianActualGeneric := compactPeriodGenericPoint .gaussian p hp

section GenericPoint

set_option maxHeartbeats 100000

variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private theorem gaussianActualGeneric_closedPoint :
    gaussianActualGeneric p hp (IsLocalRing.closedPoint (GaussianFunctionField p)) =
      genericPoint (gaussianGlobalScheme p hp) := by
  change compactPeriodGenericPoint .gaussian p hp _ = _
  rw [compactPeriodGenericPoint, Scheme.Hom.comp_apply, Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint
    (X := compactPeriodCurve .gaussian p hp) (x := genericPoint (compactPeriodCurve .gaussian p hp))

private theorem gaussianActualGeneric_over :
    gaussianActualGeneric p hp ≫ (gaussianGlobalOver p hp).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (GaussianFunctionField p))) := by
  change compactPeriodGenericPoint .gaussian p hp ≫ compactPeriodStructureMap .gaussian p hp = _
  rw [← compactGaussianAffineOpen_generic p hp, Category.assoc]
  change Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) ≫
    (compactGaussianAffineOpen p hp ≫ compactPeriodStructureMap .gaussian p hp) = _
  rw [compactGaussianAffineOpen_over_base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : ℂ →+* GaussianFunctionField p => Spec.map (CommRingCat.ofHom f))
    ((affineToField p).restrictScalars ℂ).comp_algebraMap

private theorem gaussianActualGeneric_preimage {U : (gaussianGlobalScheme p hp).Opens}
    (hU : genericPoint (gaussianGlobalScheme p hp) ∈ U) :
    ⊤ ≤ (gaussianActualGeneric p hp) ⁻¹ᵁ U := by
  exact (Scheme.preimage_eq_top_of_closedPoint_mem (gaussianActualGeneric p hp)
    (gaussianActualGeneric_closedPoint p hp ▸ hU)).ge

private def gaussianGenericSections {U : (gaussianGlobalScheme p hp).Opens}
    (hU : genericPoint (gaussianGlobalScheme p hp) ∈ U) :
    (sectionAlgebras ℂ (gaussianGlobalOver p hp)).obj (op U) ⟶
      CommAlgCat.of ℂ (GaussianFunctionField p) :=
  CommAlgCat.ofHom
    { (((gaussianActualGeneric p hp).appLE U ⊤ (gaussianActualGeneric_preimage p hp hU)) ≫
        (Scheme.ΓSpecIso (.of (GaussianFunctionField p))).hom).hom with
      commutes' := by
        intro c
        have h :=
          (gaussianActualGeneric p hp).appLE_comp_appLE (gaussianGlobalOver p hp).hom
            ⊤ U ⊤ (by simp) (gaussianActualGeneric_preimage p hp hU)
        have he := congrArg (fun f => (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f ≫
          (Scheme.ΓSpecIso (.of (GaussianFunctionField p))).hom) h
        change _ = _ at he
        simp only [gaussianActualGeneric_over] at he
        have htop : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (GaussianFunctionField p)))).appLE
            ⊤ ⊤ (by simp) = (Spec.map
                (CommRingCat.ofHom (algebraMap ℂ (GaussianFunctionField p)))).appTop := by
          simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        simp only [htop, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc] at he
        change
          (((gaussianActualGeneric p hp).appLE U ⊤
              (gaussianActualGeneric_preimage p hp hU) ≫
            (Scheme.ΓSpecIso (.of (GaussianFunctionField p))).hom).hom)
            (sectionBaseMap ℂ (gaussianGlobalOver p hp) U c) =
              algebraMap ℂ (GaussianFunctionField p) c
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) c }

private theorem gaussianGenericSections_natural {U W : (gaussianGlobalScheme p hp).Opens}
    (i : W ⟶ U) (hW : genericPoint (gaussianGlobalScheme p hp) ∈ W) :
    (sectionAlgebras ℂ (gaussianGlobalOver p hp)).map i.op ≫ gaussianGenericSections p hp hW =
      gaussianGenericSections p hp (i.le hW) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of (GaussianFunctionField p))).hom)
      ((gaussianActualGeneric p hp).map_appLE (gaussianActualGeneric_preimage p hp hW) i.op))) a

omit [Fact (Irreducible (coverPolynomial .gaussian p))] in
private theorem gaussianFinite_mem_generic :
    genericPoint (gaussianGlobalScheme p hp) ∈ gaussianFirstDifferentialOpen p hp false :=
  (gaussianChartOverlap_genericPoint p hp).1

private theorem gaussianGenericSections_finiteChart :
    (gaussianGenericSections p hp (gaussianFinite_mem_generic p hp)).hom.comp
      (chartSectionMap p hp false) = (affineToField p).restrictScalars ℂ := by
  let F := CommRingCat.of (GaussianFunctionField p)
  let u := gaussianFirstDifferentialOpen p hp false
  let e := Scheme.ΓSpecIso F
  have htop : (isAffineOpen_top (Spec F)).fromSpec = Spec.map e.inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hs := (chartOpen_isAffine p hp false).SpecMap_appLE_fromSpec (gaussianActualGeneric p hp)
    (isAffineOpen_top (Spec F)) (gaussianActualGeneric_preimage p hp (gaussianFinite_mem_generic p hp))
  have hG : Spec.map (CommRingCat.ofHom
      (gaussianGenericSections p hp (gaussianFinite_mem_generic p hp)).hom.toRingHom) ≫
      (chartOpen_isAffine p hp false).fromSpec = gaussianActualGeneric p hp := by
    change Spec.map ((gaussianActualGeneric p hp).appLE u ⊤
      (gaussianActualGeneric_preimage p hp (gaussianFinite_mem_generic p hp)) ≫ e.hom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, hs, htop, ← Category.assoc, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  let j := (chartInclusion p hp false).left
  have h : Spec.map (CommRingCat.ofHom (((gaussianGenericSections p hp
      (gaussianFinite_mem_generic p hp)).hom.comp (chartSectionMap p hp false)).toRingHom)) ≫ j =
      Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) ≫ j := by
    change Spec.map (CommRingCat.ofHom ((gaussianGenericSections p hp
      (gaussianFinite_mem_generic p hp)).hom.toRingHom.comp
        (chartSectionMap p hp false).toRingHom)) ≫ j = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      chartSectionMap_comp_scheme, hG]
    exact (compactGaussianAffineOpen_generic p hp).symm
  have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp h))
  apply AlgHom.ext
  intro a
  exact RingHom.congr_fun hr a

private theorem gaussianRawFirstForm_nonzero_at_generic :
    formsMap (gaussianGenericSections p hp (gaussianFinite_mem_generic p hp)) 1
      (localRawForm p hp false) ≠ 0 := by
  intro hz
  have he := formsMap_mk (gaussianGenericSections p hp (gaussianFinite_mem_generic p hp)) 1
    (fun _ => kaehlerChartPullback (chartSectionMap p hp false) (chartForm p hp false))
  have h₀ := he.symm.trans hz
  have h := congrArg (fun v => exteriorPower.oneEquiv (GaussianFunctionField p)
    Ω[GaussianFunctionField p⁄ℂ] v) h₀
  simp only [exteriorPower.oneEquiv_ιMulti, map_zero] at h
  change kaehlerChartPullback (gaussianGenericSections p hp (gaussianFinite_mem_generic p hp)).hom
    (kaehlerChartPullback (chartSectionMap p hp false) (gaussianFiniteFirstEigenform p hp)) = 0 at h
  rw [← kaehlerChartPullback_comp, gaussianGenericSections_finiteChart,
    gaussianFiniteFirstEigenform_toField] at h
  exact (smul_ne_zero (inv_ne_zero (coveringCoordinate_ne_zero .gaussian p)) (dt_ne_zero .gaussian p)) h

private theorem gaussianFiniteFirstLocalForm_ne_zero_aux :
    gaussianLocalFirstForm p hp false ≠ 0 := by
  intro hz
  let X := (gaussianGlobalOver p hp).left
  let J := Opens.grothendieckTopology X
  let R := X.ringCatSheaf
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf (gaussianGlobalOver p hp) 1
  let η := ((PresheafOfModules.sheafificationAdjunction.{0} (R := R) (𝟙 R.obj)).unit.app P)
  let τ := (PresheafOfModules.toPresheaf R.obj).map η
  have hLocal : Presheaf.IsLocallyInjective J τ := by
    change Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf)
    infer_instance
  let U := gaussianFirstDifferentialOpen p hp false
  let ω := localRawForm p hp false
  have hτ : τ.app (op U) ω = τ.app (op U) 0 := by
    change gaussianLocalFirstForm p hp false = (η.app (op U)) 0
    rw [map_zero, hz]
  have hc := Presheaf.equalizerSieve_mem J τ ω 0 hτ
  obtain ⟨W, i, hi, hxW⟩ := hc (genericPoint (gaussianGlobalScheme p hp)) (gaussianFinite_mem_generic p hp)
  change formsMap ((sectionAlgebras ℂ (gaussianGlobalOver p hp)).map i.op) 1 ω =
    formsMap ((sectionAlgebras ℂ (gaussianGlobalOver p hp)).map i.op) 1 0 at hi
  have h := congrArg (formsMap (gaussianGenericSections p hp hxW) 1) hi
  rw [← formsMap_comp, gaussianGenericSections_natural] at h
  exact gaussianRawFirstForm_nonzero_at_generic p hp (by simpa only [map_zero] using h)

end GenericPoint

/-- The first Gaussian eigenform survives sheafification as a nonzero section of the
actual one-form sheaf. -/
theorem gaussianLocalFirstForm_ne_zero : gaussianLocalFirstForm p hp false ≠ 0 := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact gaussianFiniteFirstLocalForm_ne_zero_aux p hp

/-- The finite and reciprocal regular sections of the Gaussian normalization come
from a nonzero global algebraic one-form. -/
theorem gaussianGlobalFirstForm_nonzero_exists :
    ∃ s : Line.Bundles.structureModule (gaussianGlobalScheme p hp) ⟶
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (gaussianGlobalOver p hp) 1,
      s ≠ 0 ∧ ∀ i, s.app (gaussianFirstDifferentialOpen p hp i)
          (1 : Γ(gaussianGlobalScheme p hp, gaussianFirstDifferentialOpen p hp i)) =
        gaussianLocalFirstForm p hp i := by
  obtain ⟨s, hs⟩ := gaussianGlobalFirstForm_exists p hp
  refine ⟨s, ?_, hs⟩
  intro hz
  have h := hs false
  rw [hz] at h
  exact gaussianLocalFirstForm_ne_zero p hp (by simpa using h.symm)

#print axioms gaussianGlobalFirstForm_nonzero_exists


#print axioms gaussianLocalKaehlerFirstForms_agree
#print axioms gaussianGlobalFirstForm_exists

end

end MumfordUpstream.CyclicPeriodCompactCurve

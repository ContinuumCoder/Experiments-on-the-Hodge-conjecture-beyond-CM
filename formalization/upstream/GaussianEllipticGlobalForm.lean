import MumfordUpstream.GaussianEllipticAffineAtlas
import MumfordUpstream.CyclicPeriodGlobalDifferential

/-! Gluing the Weierstrass differential on the actual compact auxiliary curve. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CyclicPeriodCompactCurve.PeriodFiniteChart
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped KaehlerDifferential

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev S := compactOver .E₀
private abbrev X := compactCurve .E₀
private abbrev F := CurveField .E₀

private theorem compactElliptic_separated : X.IsSeparated := by
  let : IsProper (compactStructureMap .E₀) := compactStructureMap_isProper .E₀
  rw [Scheme.isSeparated_iff,← terminal.comp_from (compactStructureMap .E₀)]
  infer_instance

private abbrev overlap : X.Opens := ellipticChartOpen false ⊓ ellipticChartOpen true

private theorem overlap_affine : IsAffineOpen overlap := by
  let : X.IsSeparated := compactElliptic_separated
  exact (ellipticChartOpen_isAffine false).inf (ellipticChartOpen_isAffine true)

private theorem generic_mem_chart (i : Bool) : genericPoint X ∈ ellipticChartOpen i := by
  rw [ellipticChartOpen_eq_opensRange]
  apply ((genericPoint_spec X).mem_open_set_iff (ellipticChartInclusion i).left.opensRange.isOpen).mpr
  obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (.of F)))
  let w := Spec.map (CommRingCat.ofHom (ellipticChartToField i).toRingHom) z
  exact ⟨(ellipticChartInclusion i).left w,Set.mem_univ _,⟨w,rfl⟩⟩

private theorem generic_mem_overlap : genericPoint X ∈ overlap :=
  ⟨generic_mem_chart false,generic_mem_chart true⟩

private instance : Nonempty overlap :=
  ⟨⟨genericPoint X,generic_mem_overlap⟩⟩

private abbrev O := (sectionAlgebras ℂ S).obj (op overlap)
private abbrev j := schemeComplexPoints.affineOpenSchemeMap S overlap overlap_affine

local instance : Algebra O X.functionField :=
  show Algebra Γ(X, overlap) X.functionField from inferInstance

private def overlapGenericRingHom : O →+* F :=
  (compactFunctionFieldEquiv .E₀).toRingHom.comp (algebraMap O X.functionField)

private theorem overlapGenericRingHom_spec :
    Spec.map (CommRingCat.ofHom overlapGenericRingHom) ≫ j.left = compactAuxiliaryGenericPoint .E₀ := by
  unfold overlapGenericRingHom compactAuxiliaryGenericPoint
  rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  congr 1
  exact overlap_affine.fromSpecStalk_eq_fromSpecStalk generic_mem_overlap

private def overlapToField : O →ₐ[ℂ] F := by
  refine ⟨overlapGenericRingHom,?_⟩
  have hBase : j.left ≫ compactStructureMap .E₀ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ O)) := j.w
  have h : Spec.map (CommRingCat.ofHom (overlapGenericRingHom.comp (algebraMap ℂ O))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F)) := by
    rw [CommRingCat.ofHom_comp,Spec.map_comp,← hBase,← Category.assoc,
      overlapGenericRingHom_spec,compactAuxiliaryGenericPoint_over_base]
  exact fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) c

private theorem chartDifferential_injective_of_fractionField {A K : Type}
    [CommRing A] [Field K] [Algebra ℂ A] [Algebra ℂ K] [Algebra.Smooth ℂ A]
    (f : A →ₐ[ℂ] K) (hFrac : letI : Algebra A K := f.toAlgebra; IsFractionRing A K) :
    Function.Injective (kaehlerChartPullback f) := by
  let : Algebra A K := f.toAlgebra
  let : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : IsFractionRing A K := hFrac
  let : IsDomain A := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  exact Mumford.smooth_kaehler_map_fraction_injective ℂ A K

private theorem overlap_fractionField :
    letI : Algebra O F := overlapToField.toAlgebra; IsFractionRing O F := by
  let : Algebra O F := overlapToField.toAlgebra
  let : IsFractionRing O X.functionField := functionField_isFractionRing_of_isAffineOpen _ _ overlap_affine
  let e : X.functionField ≃ₐ[O] F :=
    AlgEquiv.ofRingEquiv (f := compactFunctionFieldEquiv .E₀) (fun _ => rfl)
  exact IsFractionRing.of_algEquiv e

private theorem overlap_pullback_injective : Function.Injective (kaehlerChartPullback overlapToField) := by
  let : SmoothOfRelativeDimension 1 (compactStructureMap .E₀) := compactAuxiliary_smoothDimensionOne .E₀
  let : Smooth S.hom := SmoothOfRelativeDimension.smooth 1 (compactStructureMap .E₀)
  let : Algebra.Smooth ℂ O := schemeComplexPoints.affineOpenAlgebra_smooth S overlap overlap_affine
  exact chartDifferential_injective_of_fractionField overlapToField overlap_fractionField

private theorem overlap_le_chart (i : Bool) : overlap ≤ ellipticChartOpen i := by
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev sec (i : Bool) := (sectionAlgebras ℂ S).obj (op (ellipticChartOpen i))
private abbrev jSec (i : Bool) :=
  schemeComplexPoints.affineOpenSchemeMap S (ellipticChartOpen i) (ellipticChartOpen_isAffine i)

private theorem sectionChart_range (i : Bool) :
    Set.range (jSec i).left = Set.range (ellipticChartInclusion i).left := by
  change Set.range (ellipticChartOpen_isAffine i).fromSpec = _
  rw [(ellipticChartOpen_isAffine i).range_fromSpec,ellipticChartOpen_eq_opensRange]
  rfl

private def chartToSections (i : Bool) : ellipticChartRing i →ₐ[ℂ] sec i :=
  affineChartRestriction (ellipticChartInclusion i) (jSec i)
    (ellipticChartInclusion_isOpenImmersion i) (le_of_eq (sectionChart_range i))

private theorem chartToSections_spec (i : Bool) :
    Spec.map (CommRingCat.ofHom (chartToSections i).toRingHom) ≫ (ellipticChartInclusion i).left =
      (jSec i).left :=
  affineChartRestriction_spec _ _ _ _

/-- The written chart coordinates are the section algebra of the corresponding affine open. -/
def ellipticChartSectionsEquiv (i : Bool) : ellipticChartRing i ≃ₐ[ℂ] sec i := by
  let f := (ellipticChartInclusion i).left
  let g := (jSec i).left
  let a := CommRingCat.ofHom (chartToSections i).toRingHom
  let q := IsOpenImmersion.lift g f (le_of_eq (sectionChart_range i).symm)
  have hq : q ≫ g = f := IsOpenImmersion.lift_fac g f _
  have ha : Spec.map a ≫ f = g := chartToSections_spec i
  have h₁ : Spec.map a ≫ q = 𝟙 _ := by
    apply (cancel_mono g).mp
    rw [Category.assoc,hq,ha,Category.id_comp]
  have h₂ : q ≫ Spec.map a = 𝟙 _ := by
    apply (cancel_mono f).mp
    rw [Category.assoc,ha,hq,Category.id_comp]
  let : IsIso (Spec.map a) := ⟨⟨q,h₁,h₂⟩⟩
  let : IsIso (Scheme.Spec.map a.op) := inferInstanceAs (IsIso (Spec.map a))
  let : IsIso a.op := isIso_of_reflects_iso a.op Scheme.Spec
  let : IsIso a := isIso_of_op a
  exact AlgEquiv.ofBijective (chartToSections i) (ConcreteCategory.bijective_of_isIso a)

theorem ellipticChartSectionsEquiv_spec (i : Bool) :
    Spec.map (CommRingCat.ofHom (ellipticChartSectionsEquiv i).toRingHom) ≫
      (ellipticChartInclusion i).left = (ellipticChartOpen_isAffine i).fromSpec :=
  chartToSections_spec i

private abbrev restriction (i : Bool) :=
  (sectionAlgebras ℂ S).map (homOfLE (overlap_le_chart i)).op

private theorem chartToSections_generic (i : Bool) :
    overlapToField.comp ((restriction i).hom.comp (chartToSections i)) = ellipticChartToField i := by
  have hInc : Spec.map (CommRingCat.ofHom ((restriction i).hom.comp (chartToSections i)).toRingHom) ≫
      (ellipticChartInclusion i).left = j.left := by
    change Spec.map (CommRingCat.ofHom ((restriction i).hom.toRingHom.comp
      (chartToSections i).toRingHom)) ≫ (ellipticChartInclusion i).left = _
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,chartToSections_spec]
    exact (ellipticChartOpen_isAffine i).map_fromSpec overlap_affine (homOfLE (overlap_le_chart i)).op
  have h : Spec.map (CommRingCat.ofHom
      (overlapToField.comp ((restriction i).hom.comp (chartToSections i))).toRingHom) ≫
        (ellipticChartInclusion i).left = compactAuxiliaryGenericPoint .E₀ := by
    change Spec.map (CommRingCat.ofHom (overlapToField.toRingHom.comp
      ((restriction i).hom.comp (chartToSections i)).toRingHom)) ≫ (ellipticChartInclusion i).left = _
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,hInc]
    exact overlapGenericRingHom_spec
  have h' := (cancel_mono (ellipticChartInclusion i).left).mp (h.trans (ellipticChartToField_generic i).symm)
  exact AlgHom.ext fun u => RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h')) u

def ellipticChartDifferential (i : Bool) : Ω[ellipticChartRing i⁄ℂ] :=
  match i with
  | false => ellipticAffineDifferential
  | true => ellipticReciprocalDifferential

private abbrev localForm (i : Bool) := kaehlerChartPullback (chartToSections i) (ellipticChartDifferential i)

private theorem localForms_agree :
    kaehlerChartPullback (restriction false).hom (localForm false) =
      kaehlerChartPullback (restriction true).hom (localForm true) := by
  apply overlap_pullback_injective
  rw [← kaehlerChartPullback_comp,← kaehlerChartPullback_comp,
    ← kaehlerChartPullback_comp,← kaehlerChartPullback_comp]
  rw [AlgHom.comp_assoc,AlgHom.comp_assoc,chartToSections_generic,chartToSections_generic]
  exact ellipticReciprocalDifferential_toField.symm

abbrev EllipticOneForms := Exterior.ModuleSheaf.exteriorFormsModuleSheaf S 1

def compactEllipticLocalForm (i : Bool) : Γ(EllipticOneForms, ellipticChartOpen i) :=
  nativeExteriorSection S 1 _ (exteriorPower.ιMulti (sec i) 1 fun _ => localForm i)

/-- The affine expression of the Weierstrass form on the actual section ring. -/
theorem compactEllipticLocalForm_eq (i : Bool) :
    let A := sec i
    let ω := kaehlerChartPullback (ellipticChartSectionsEquiv i).toAlgHom
      (ellipticChartDifferential i)
    compactEllipticLocalForm i = nativeExteriorSection S 1 _ (exteriorPower.ιMulti A 1 fun _ => ω) := rfl

private theorem localSection_restrict (i : Bool) :
    EllipticOneForms.presheaf.map (homOfLE (overlap_le_chart i)).op (compactEllipticLocalForm i) =
    nativeExteriorSection S 1 overlap (exteriorPower.ιMulti O 1 fun _ =>
      kaehlerChartPullback (restriction i).hom (localForm i)) := by
  rw [compactEllipticLocalForm,nativeExteriorSection_restrict]
  exact congrArg (nativeExteriorSection S 1 overlap)
    (formsMap_mk (restriction i) 1 (fun _ => localForm i))

/-- The original smooth projective normalization carries the regular invariant differential. -/
theorem exists_compactEllipticInvariantDifferential :
    ∃ s : Line.Bundles.structureModule X ⟶ EllipticOneForms,
      ∀ i, s.app (ellipticChartOpen i) (1 : Γ(X, ellipticChartOpen i)) = compactEllipticLocalForm i := by
  let W (i j : Bool) := if i = j then ellipticChartOpen i else overlap
  have hW (i j : Bool) : W i j = ellipticChartOpen i ⊓ ellipticChartOpen j := by
    cases i <;> cases j <;> simp [W,overlap,inf_comm]
  refine (SectionOverlap.Construction.SectionOverlapGluing.glue EllipticOneForms
    _ ellipticChartOpen_covers W
    (fun i j => (hW i j).le.trans inf_le_left) (fun i j => (hW i j).le.trans inf_le_right)
    hW compactEllipticLocalForm ?_).exists
  intro i j
  cases i <;> cases j
  · rfl
  · change EllipticOneForms.presheaf.map (homOfLE (overlap_le_chart false)).op (compactEllipticLocalForm false) =
      EllipticOneForms.presheaf.map (homOfLE (overlap_le_chart true)).op (compactEllipticLocalForm true)
    rw [localSection_restrict,localSection_restrict,localForms_agree]
  · change EllipticOneForms.presheaf.map (homOfLE (overlap_le_chart true)).op (compactEllipticLocalForm true) =
      EllipticOneForms.presheaf.map (homOfLE (overlap_le_chart false)).op (compactEllipticLocalForm false)
    rw [localSection_restrict,localSection_restrict,localForms_agree]
  · rfl

#print axioms exists_compactEllipticInvariantDifferential

end

end MumfordUpstream.GaussianAuxiliaryCurves

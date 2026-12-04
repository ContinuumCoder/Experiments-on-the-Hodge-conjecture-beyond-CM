import MumfordUpstream.CyclicGaussianNativeOverlap
import MumfordUpstream.CyclicEisensteinRegularDifferential
import MumfordUpstream.CyclicEisensteinSmoothProjective

/-! The actual intersection of the finite and reciprocal charts of the cyclic period curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization Mumford.CyclicEisensteinAffineNormalization
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The finite affine normalization, with its actual generic map and complex structure map. -/
structure PeriodFiniteChart where
  algebra : CommAlgCat ℂ
  inclusion : affineComplexTest algebra ⟶ compactPeriodOver b p hp
  immersion : IsOpenImmersion inclusion.left
  generic : algebra →ₐ[ℂ] CurveField b p
  generic_spec : Spec.map (CommRingCat.ofHom generic.toRingHom) ≫ inclusion.left =
    compactPeriodGenericPoint b p hp
  structureSmooth : Smooth (compactPeriodStructureMap b p hp)
  covers : ∀ x : compactPeriodCurve b p hp,
    x ∈ Set.range inclusion.left ∨ x ∈ Set.range (compactPeriodReciprocalOpen b p hp)

private def gaussianPeriodFiniteChart : PeriodFiniteChart .gaussian p hp :=
  {
      algebra := CommAlgCat.of ℂ (GaussianAffineRing p)
      inclusion := Over.homMk (compactGaussianAffineOpen p hp) (compactGaussianAffineOpen_over_base p hp)
      immersion := compactGaussianAffineOpen_isOpenImmersion p hp
      generic := (affineToField p).restrictScalars ℂ
      generic_spec := compactGaussianAffineOpen_generic p hp
      structureSmooth := compactGaussianStructureMap_smooth p hp
      covers := compactPeriod_finiteReciprocal_covers .gaussian p hp (compactGaussianAffineOpen p hp)
        (compactGaussianAffineOpen_range p hp) }
private def eisensteinPeriodFiniteChart : PeriodFiniteChart .eisenstein p hp := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  exact {
      algebra := CommAlgCat.of ℂ (EisensteinAffineRing p)
      inclusion := Over.homMk (compactEisensteinAffineOpen p hp)
        (compactEisensteinAffineOpen_over_base p hp)
      immersion := compactEisensteinAffineOpen_isOpenImmersion p hp
      generic := (eisensteinAffineToField p).restrictScalars ℂ
      generic_spec := by
        change Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom) ≫
          compactEisensteinAffineOpen p hp = compactPeriodGenericPoint .eisenstein p hp
        exact compactEisensteinAffineOpen_generic p hp
      structureSmooth := compactEisensteinStructureMap_smooth p hp
      covers := compactPeriod_finiteReciprocal_covers .eisenstein p hp (compactEisensteinAffineOpen p hp)
        (compactEisensteinAffineOpen_range p hp) }

/-- Use the finite normalization already proved for the selected cover. -/
def periodFiniteChart : PeriodFiniteChart b p hp :=
  match b with
  | .gaussian => gaussianPeriodFiniteChart p hp
  | .eisenstein => eisensteinPeriodFiniteChart p hp

namespace PeriodFiniteChart

variable {b p hp} (F : PeriodFiniteChart b p hp)

private abbrev X := compactPeriodCurve b p hp

local instance finiteImmersion : IsOpenImmersion F.inclusion.left := F.immersion

local instance reciprocalImmersion : IsOpenImmersion (compactPeriodReciprocalOpen b p hp) :=
  compactPeriodReciprocalOpen_isOpenImmersion b p hp

private theorem separated : (X (b := b) (p := p) (hp := hp)).IsSeparated := by
  let : IsProper (compactPeriodStructureMap b p hp) := compactPeriodStructureMap_isProper b p hp
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (compactPeriodStructureMap b p hp)]
  infer_instance

/-- The two models are intersected as opens of the same proper normalization. -/
def overlap : (X (b := b) (p := p) (hp := hp)).Opens :=
  F.inclusion.left.opensRange ⊓ (compactPeriodReciprocalOpen b p hp).opensRange

theorem overlap_affine : IsAffineOpen F.overlap := by
  let : (compactPeriodOver b p hp).left.IsSeparated := separated (hp := hp)
  have hf := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion F.inclusion.left).mpr
    (isAffineOpen_top (Spec (.of F.algebra)))
  have hr := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (compactPeriodReciprocalOpen b p hp)).mpr
    (isAffineOpen_top (Spec (.of (ReciprocalOpenRing b p))))
  rw [Scheme.Hom.image_top_eq_opensRange] at hf hr
  exact hf.inf hr

theorem generic_mem_overlap : genericPoint (X (b := b) (p := p) (hp := hp)) ∈ F.overlap := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  constructor
  · apply ((genericPoint_spec (X (b := b) (p := p) (hp := hp))).mem_open_set_iff
      F.inclusion.left.opensRange.isOpen).mpr
    let q := Spec.map (CommRingCat.ofHom F.generic.toRingHom)
      (genericPoint (Spec (.of (CurveField b p))))
    exact ⟨F.inclusion.left q, Set.mem_univ _, ⟨q, rfl⟩⟩
  · apply ((genericPoint_spec (X (b := b) (p := p) (hp := hp))).mem_open_set_iff
      (compactPeriodReciprocalOpen b p hp).opensRange.isOpen).mpr
    let q := Spec.map (CommRingCat.ofHom (reciprocalOpenGenericFieldMap b p))
      (genericPoint (Spec (.of (CurveField b p))))
    exact ⟨compactPeriodReciprocalOpen b p hp q, Set.mem_univ _, ⟨q, rfl⟩⟩

local instance overlapNonempty : Nonempty F.overlap :=
  ⟨⟨genericPoint (X (b := b) (p := p) (hp := hp)), F.generic_mem_overlap⟩⟩

abbrev overlapAlgebra : CommAlgCat ℂ :=
  schemeComplexPoints.affineOpenAlgebra (compactPeriodOver b p hp) F.overlap

def overlapInclusion :=
  schemeComplexPoints.affineOpenSchemeMap (compactPeriodOver b p hp) F.overlap F.overlap_affine

local instance overlapFieldAlgebra :
    Algebra F.overlapAlgebra (X (b := b) (p := p) (hp := hp)).functionField :=
  (show Algebra Γ(X (b := b) (p := p) (hp := hp), F.overlap) _ from inferInstance)

private def genericRingMap : F.overlapAlgebra →+* CurveField b p :=
  (compactPeriodFunctionFieldEquiv b p hp).toRingHom.comp
    (algebraMap F.overlapAlgebra (X (b := b) (p := p) (hp := hp)).functionField)

private theorem genericRingMap_spec :
    Spec.map (CommRingCat.ofHom F.genericRingMap) ≫ F.overlapInclusion.left =
      compactPeriodGenericPoint b p hp := by
  unfold genericRingMap compactPeriodGenericPoint
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  congr 1
  exact F.overlap_affine.fromSpecStalk_eq_fromSpecStalk F.generic_mem_overlap

private theorem genericRingMap_base :
    F.genericRingMap.comp (algebraMap ℂ F.overlapAlgebra) = algebraMap ℂ (CurveField b p) := by
  have h : Spec.map (CommRingCat.ofHom (F.genericRingMap.comp (algebraMap ℂ F.overlapAlgebra))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (CurveField b p))) := by
    have hf := F.overlapInclusion.w
    have hι := F.inclusion.w
    change F.overlapInclusion.left ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F.overlapAlgebra)) at hf
    change F.inclusion.left ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F.algebra)) at hι
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hf, ← Category.assoc,
      genericRingMap_spec, ← F.generic_spec, Category.assoc, hι,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : ℂ →+* CurveField b p => Spec.map (CommRingCat.ofHom f))
    exact F.generic.comp_algebraMap
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def overlapGeneric : F.overlapAlgebra →ₐ[ℂ] CurveField b p :=
  ⟨F.genericRingMap, fun c => RingHom.congr_fun F.genericRingMap_base c⟩

/-- The generic algebra map gives the actual generic point of the compact curve. -/
theorem overlapGeneric_spec :
    Spec.map (CommRingCat.ofHom F.overlapGeneric.toRingHom) ≫ F.overlapInclusion.left =
      compactPeriodGenericPoint b p hp :=
  F.genericRingMap_spec

/-- On the affine overlap, regular differentials inject into the original function field. -/
theorem overlap_differential_injective : Function.Injective (kaehlerChartPullback F.overlapGeneric) := by
  let A := F.overlapAlgebra
  let E := CurveField b p
  let Y := X (b := b) (p := p) (hp := hp)
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : Algebra A E := F.overlapGeneric.toAlgebra
  let : IsScalarTower ℂ A E := IsScalarTower.of_algebraMap_eq' F.overlapGeneric.comp_algebraMap.symm
  let : IsFractionRing A Y.functionField := functionField_isFractionRing_of_isAffineOpen _ _ F.overlap_affine
  let e : Y.functionField ≃ₐ[A] E :=
    AlgEquiv.ofRingEquiv (f := compactPeriodFunctionFieldEquiv b p hp) (fun _ => rfl)
  let : IsFractionRing A E := IsFractionRing.of_algEquiv e
  let : IsDomain A := Function.Injective.isDomain _ (IsFractionRing.injective A E)
  let : Smooth (compactPeriodOver b p hp).hom := F.structureSmooth
  let : Algebra.Smooth ℂ A :=
    schemeComplexPoints.affineOpenAlgebra_smooth (compactPeriodOver b p hp) F.overlap F.overlap_affine
  exact Mumford.smooth_kaehler_map_fraction_injective ℂ A E

/-- The restriction to an affine open contained in the image of another chart, over the base. -/
def factorAffineChart {S T : CommAlgCat ℂ} {Y : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (i : affineComplexTest S ⟶ Y) (j : affineComplexTest T ⟶ Y)
    (hi : IsOpenImmersion i.left) (hrange : Set.range j.left ⊆ Set.range i.left) :
    affineComplexTest T ⟶ affineComplexTest S := by
  let := hi
  refine Over.homMk (IsOpenImmersion.lift i.left j.left hrange) ?_
  rw [← i.w, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact j.w

def affineChartRestriction {S T : CommAlgCat ℂ} {Y : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (i : affineComplexTest S ⟶ Y) (j : affineComplexTest T ⟶ Y)
    (hi : IsOpenImmersion i.left) (hrange : Set.range j.left ⊆ Set.range i.left) :
    S →ₐ[ℂ] T :=
  (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ S T).symm
    (factorAffineChart i j hi hrange)

theorem affineChartRestriction_spec {S T : CommAlgCat ℂ} {Y : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    (i : affineComplexTest S ⟶ Y) (j : affineComplexTest T ⟶ Y)
    (hi : IsOpenImmersion i.left) (hrange : Set.range j.left ⊆ Set.range i.left) :
    Spec.map (CommRingCat.ofHom (affineChartRestriction i j hi hrange).toRingHom) ≫ i.left = j.left := by
  have h :=
    (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ S T).apply_symm_apply
      (factorAffineChart i j hi hrange)
  rw [show Spec.map (CommRingCat.ofHom (affineChartRestriction i j hi hrange).toRingHom) =
    (factorAffineChart i j hi hrange).left from congrArg (fun f => f.left) h]
  let := hi
  exact IsOpenImmersion.lift_fac _ _ _

def reciprocalChart :
    affineComplexTest (CommAlgCat.of ℂ (ReciprocalOpenRing b p)) ⟶ compactPeriodOver b p hp :=
  Over.homMk (compactPeriodReciprocalOpen b p hp) (compactPeriodReciprocalOpen_over_base b p hp)

theorem overlapRange (x : X (b := b) (p := p) (hp := hp)) :
    x ∈ Set.range F.overlapInclusion.left ↔ x ∈ F.overlap := by
  change x ∈ Set.range F.overlap_affine.fromSpec ↔ _
  rw [F.overlap_affine.range_fromSpec]
  rfl

def finiteRestriction : F.algebra →ₐ[ℂ] F.overlapAlgebra :=
  affineChartRestriction F.inclusion F.overlapInclusion F.immersion
    (fun x hx => ((F.overlapRange x).mp hx).1)

def reciprocalRestriction : ReciprocalOpenRing b p →ₐ[ℂ] F.overlapAlgebra :=
  affineChartRestriction (reciprocalChart (b := b) (p := p) (hp := hp)) F.overlapInclusion
    (compactPeriodReciprocalOpen_isOpenImmersion b p hp) (fun x hx => ((F.overlapRange x).mp hx).2)

theorem finiteRestriction_spec :
    Spec.map (CommRingCat.ofHom F.finiteRestriction.toRingHom) ≫ F.inclusion.left =
      F.overlapInclusion.left :=
  affineChartRestriction_spec _ _ _ _

theorem reciprocalRestriction_spec :
    Spec.map (CommRingCat.ofHom F.reciprocalRestriction.toRingHom) ≫ compactPeriodReciprocalOpen b p hp =
      F.overlapInclusion.left :=
  affineChartRestriction_spec _ _ _ _

private theorem restriction_generic {S : CommAlgCat ℂ} (i : affineComplexTest S ⟶ compactPeriodOver b p hp)
    (hi : IsOpenImmersion i.left) (f : S →ₐ[ℂ] F.overlapAlgebra)
    (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ i.left = F.overlapInclusion.left)
    (g : S →ₐ[ℂ] CurveField b p)
    (hg : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ i.left = compactPeriodGenericPoint b p hp) :
    F.overlapGeneric.comp f = g := by
  let := hi
  have h : Spec.map (CommRingCat.ofHom (F.overlapGeneric.toRingHom.comp f.toRingHom)) ≫ i.left =
      compactPeriodGenericPoint b p hp := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hf]
    exact F.genericRingMap_spec
  have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono i.left).mp (h.trans hg.symm)))
  exact AlgHom.ext (fun x => RingHom.congr_fun hr x)

theorem finiteRestriction_generic : F.overlapGeneric.comp F.finiteRestriction = F.generic :=
  F.restriction_generic F.inclusion F.immersion _ F.finiteRestriction_spec _ F.generic_spec

theorem reciprocalRestriction_generic [Fact (Irreducible (coverPolynomial b p))] :
    F.overlapGeneric.comp F.reciprocalRestriction = reciprocalOpenToField b p :=
  F.restriction_generic (reciprocalChart (b := b) (p := p) (hp := hp))
    (compactPeriodReciprocalOpen_isOpenImmersion b p hp) _ F.reciprocalRestriction_spec _
    (compactPeriodReciprocalOpen_generic b p hp)

/-- The restrictions of any two chart differentials coincide if their images in
the original function field coincide. -/
theorem differentials_agree [Fact (Irreducible (coverPolynomial b p))]
    (ω : Ω[F.algebra⁄ℂ]) (η : Ω[ReciprocalOpenRing b p⁄ℂ])
    (h : kaehlerChartPullback F.generic ω = kaehlerChartPullback (reciprocalOpenToField b p) η) :
    kaehlerChartPullback F.finiteRestriction ω =
      kaehlerChartPullback F.reciprocalRestriction η := by
  apply F.overlap_differential_injective
  simp only [← kaehlerChartPullback_comp, F.finiteRestriction_generic,
    F.reciprocalRestriction_generic]
  exact h

/-- The two canonical regular forms have equal restrictions in the actual affine intersection. -/
theorem firstEigenforms_agree [Fact (Irreducible (coverPolynomial b p))] (ω : Ω[F.algebra⁄ℂ])
    (hω : kaehlerChartPullback F.generic ω = firstDifferential b p) :
    kaehlerChartPullback F.finiteRestriction ω =
      kaehlerChartPullback F.reciprocalRestriction (reciprocalFirstEigenform b p) :=
  F.differentials_agree ω _ (hω.trans (reciprocalFirstEigenform_toField b p).symm)

end PeriodFiniteChart

/-- The Eisenstein finite and reciprocal representatives agree in the actual normalization. -/
theorem eisensteinFirstEigenforms_agree_on_overlap :
    let F := periodFiniteChart .eisenstein p hp
    kaehlerChartPullback F.finiteRestriction (eisensteinFiniteFirstEigenform p hp) =
      kaehlerChartPullback F.reciprocalRestriction (reciprocalFirstEigenform .eisenstein p) := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  exact (periodFiniteChart .eisenstein p hp).firstEigenforms_agree _ (eisensteinFiniteFirstEigenform_toField p hp)

#print axioms PeriodFiniteChart.firstEigenforms_agree
#print axioms PeriodFiniteChart.differentials_agree
#print axioms eisensteinFirstEigenforms_agree_on_overlap

end

end MumfordUpstream.CyclicPeriodCompactCurve

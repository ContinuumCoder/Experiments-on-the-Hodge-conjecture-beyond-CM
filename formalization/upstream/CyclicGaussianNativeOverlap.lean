import MumfordUpstream.CyclicReciprocalRegularDifferential
import Mumford.SmoothKaehlerFraction
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.DifferentialScalarMap
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineOpenSmooth

/-! The overlap of the two actual smooth charts is an affine open containing
the generic point of the actual Gaussian normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FormConstants
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := compactPeriodCurve .gaussian p hp
private abbrev E := CurveField .gaussian p
private abbrev gF := compactGaussianAffineOpen p hp
private abbrev gR := compactPeriodReciprocalOpen .gaussian p hp

local instance : IsOpenImmersion (gF p hp) := compactGaussianAffineOpen_isOpenImmersion p hp
local instance : IsOpenImmersion (gR p hp) := compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp

private theorem gaussianSeparated : (X p hp).IsSeparated := by
  let : IsProper (compactPeriodStructureMap .gaussian p hp) := compactPeriodStructureMap_isProper .gaussian p hp
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (compactPeriodStructureMap .gaussian p hp)]
  infer_instance

/-- The actual common open of the Gaussian finite and reciprocal equations. -/
def gaussianChartOverlap : (X p hp).Opens :=
  (gF p hp).opensRange ⊓ (gR p hp).opensRange

theorem gaussianChartOverlap_isAffineOpen : IsAffineOpen (gaussianChartOverlap p hp) := by
  let : (X p hp).IsSeparated := gaussianSeparated p hp
  have hf := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (gF p hp)).mpr
    (isAffineOpen_top (Spec (.of (GaussianAffineRing p))))
  have hr := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (gR p hp)).mpr
    (isAffineOpen_top (Spec (.of (ReciprocalOpenRing .gaussian p))))
  rw [Scheme.Hom.image_top_eq_opensRange] at hf hr
  exact hf.inf hr

private theorem gaussianChartGeneric_mem_finite : genericPoint (X p hp) ∈ (gF p hp).opensRange := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  apply ((genericPoint_spec (X p hp)).mem_open_set_iff (gF p hp).opensRange.isOpen).mpr
  let q := Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) (genericPoint (Spec (.of (E p))))
  exact ⟨(gF p hp) q, Set.mem_univ _, ⟨q, rfl⟩⟩

private theorem gaussianChartGeneric_mem_reciprocal : genericPoint (X p hp) ∈ (gR p hp).opensRange := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  apply ((genericPoint_spec (X p hp)).mem_open_set_iff (gR p hp).opensRange.isOpen).mpr
  let q := Spec.map (CommRingCat.ofHom (reciprocalOpenGenericFieldMap .gaussian p))
    (genericPoint (Spec (.of (E p))))
  exact ⟨(gR p hp) q, Set.mem_univ _, ⟨q, rfl⟩⟩

theorem gaussianChartOverlap_genericPoint : genericPoint (X p hp) ∈ gaussianChartOverlap p hp :=
  ⟨gaussianChartGeneric_mem_finite p hp, gaussianChartGeneric_mem_reciprocal p hp⟩

local instance : Nonempty (gaussianChartOverlap p hp) :=
  ⟨⟨genericPoint (X p hp), gaussianChartOverlap_genericPoint p hp⟩⟩

/-- The actual coordinate ring on the intersection has the same fraction field as the proper curve. -/
theorem gaussianChartOverlap_isFractionRing :
    IsFractionRing Γ(X p hp, gaussianChartOverlap p hp) (X p hp).functionField := by
  exact functionField_isFractionRing_of_isAffineOpen _ _
    (gaussianChartOverlap_isAffineOpen p hp)

abbrev gaussianOverlapAlgebra : CommAlgCat ℂ :=
  schemeComplexPoints.affineOpenAlgebra (compactPeriodOver .gaussian p hp) (gaussianChartOverlap p hp)

local instance overlapFieldAlgebra :
    Algebra (gaussianOverlapAlgebra p hp) (X p hp).functionField :=
  (show Algebra Γ(X p hp, gaussianChartOverlap p hp) (X p hp).functionField from inferInstance)

private def overlapOpenOver :=
  schemeComplexPoints.affineOpenSchemeMap (compactPeriodOver .gaussian p hp)
    (gaussianChartOverlap p hp) (gaussianChartOverlap_isAffineOpen p hp)

private def overlapGenericRingHom : gaussianOverlapAlgebra p hp →+* E p :=
  (compactPeriodFunctionFieldEquiv .gaussian p hp).toRingHom.comp
    (algebraMap (gaussianOverlapAlgebra p hp) (X p hp).functionField)

private theorem overlapGenericRingHom_commutes_onScheme :
    Spec.map (CommRingCat.ofHom (overlapGenericRingHom p hp)) ≫ (overlapOpenOver p hp).left =
      compactPeriodGenericPoint .gaussian p hp := by
  unfold overlapGenericRingHom compactPeriodGenericPoint
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  congr 1
  exact (gaussianChartOverlap_isAffineOpen p hp).fromSpecStalk_eq_fromSpecStalk
    (gaussianChartOverlap_genericPoint p hp)

private theorem overlapGenericRingHom_over_complex :
    (overlapGenericRingHom p hp).comp (algebraMap ℂ (gaussianOverlapAlgebra p hp)) =
      algebraMap ℂ (E p) := by
  have hSpec : Spec.map (CommRingCat.ofHom ((overlapGenericRingHom p hp).comp
        (algebraMap ℂ (gaussianOverlapAlgebra p hp)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (E p))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    have hBase := (overlapOpenOver p hp).w
    change (overlapOpenOver p hp).left ≫ compactPeriodStructureMap .gaussian p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (gaussianOverlapAlgebra p hp))) at hBase
    rw [← hBase, ← Category.assoc, overlapGenericRingHom_commutes_onScheme,
      ← compactGaussianAffineOpen_generic p hp, Category.assoc]
    change Spec.map (CommRingCat.ofHom (affineToField p).toRingHom) ≫
      (compactGaussianAffineOpen p hp ≫ compactPeriodStructureMap .gaussian p hp) = _
    rw [compactGaussianAffineOpen_over_base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : ℂ →+* E p => Spec.map (CommRingCat.ofHom f))
    exact ((affineToField p).restrictScalars ℂ).comp_algebraMap
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)

def overlapGenericAlgHom : gaussianOverlapAlgebra p hp →ₐ[ℂ] E p :=
  ⟨overlapGenericRingHom p hp, fun c => RingHom.congr_fun (overlapGenericRingHom_over_complex p hp) c⟩

/-- A regular differential on the actual affine intersection is determined by its
image in the actual original Kummer function field. -/
theorem gaussianChartOverlap_kaehler_injective :
    Function.Injective (kaehlerChartPullback (overlapGenericAlgHom p hp)) := by
  let A := gaussianOverlapAlgebra p hp
  let E₀ := E p
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  let : Algebra A E₀ := (overlapGenericAlgHom p hp).toAlgebra
  let : IsScalarTower ℂ A E₀ := IsScalarTower.of_algebraMap_eq' (overlapGenericAlgHom p hp).comp_algebraMap.symm
  let : IsFractionRing A (X p hp).functionField := gaussianChartOverlap_isFractionRing p hp
  let e : (X p hp).functionField ≃ₐ[A] E₀ :=
    AlgEquiv.ofRingEquiv (f := compactPeriodFunctionFieldEquiv .gaussian p hp) (fun _ => rfl)
  let : IsFractionRing A E₀ := IsFractionRing.of_algEquiv e
  let : IsDomain A := Function.Injective.isDomain _ (IsFractionRing.injective A E₀)
  let : Smooth (compactPeriodOver .gaussian p hp).hom := compactGaussianStructureMap_smooth p hp
  let : Algebra.Smooth ℂ A := schemeComplexPoints.affineOpenAlgebra_smooth
    (compactPeriodOver .gaussian p hp) (gaussianChartOverlap p hp)
      (gaussianChartOverlap_isAffineOpen p hp)
  exact Mumford.smooth_kaehler_map_fraction_injective ℂ A E₀

private def throughOverlapChart {S : CommAlgCat ℂ}
    (i : affineComplexTest S ⟶ compactPeriodOver .gaussian p hp)
    (hi : IsOpenImmersion i.left)
    (hrange : Set.range (overlapOpenOver p hp).left ⊆ Set.range i.left) :
    affineComplexTest (gaussianOverlapAlgebra p hp) ⟶ affineComplexTest S := by
  let := hi
  let j := IsOpenImmersion.lift i.left (overlapOpenOver p hp).left hrange
  refine Over.homMk j ?_
  rw [← i.w, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact (overlapOpenOver p hp).w

private theorem throughOverlapChart_comp {S : CommAlgCat ℂ}
    (i : affineComplexTest S ⟶ compactPeriodOver .gaussian p hp)
    (hi : IsOpenImmersion i.left)
    (hrange : Set.range (overlapOpenOver p hp).left ⊆ Set.range i.left) :
    throughOverlapChart p hp i hi hrange ≫ i = overlapOpenOver p hp := by
  let := hi
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

private def overlapRestriction {S : CommAlgCat ℂ}
    (i : affineComplexTest S ⟶ compactPeriodOver .gaussian p hp)
    (hi : IsOpenImmersion i.left)
    (hrange : Set.range (overlapOpenOver p hp).left ⊆ Set.range i.left) :
    S →ₐ[ℂ] gaussianOverlapAlgebra p hp :=
  (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ S (gaussianOverlapAlgebra p hp)).symm
    (throughOverlapChart p hp i hi hrange)

private theorem overlapRestriction_generic {S : CommAlgCat ℂ}
    (i : affineComplexTest S ⟶ compactPeriodOver .gaussian p hp)
    (hi : IsOpenImmersion i.left)
    (hrange : Set.range (overlapOpenOver p hp).left ⊆ Set.range i.left)
    (g : S →ₐ[ℂ] E p)
    (hg : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ i.left = compactPeriodGenericPoint .gaussian p hp) :
    (overlapGenericAlgHom p hp).comp (overlapRestriction p hp i hi hrange) = g := by
  let := hi
  let f := overlapRestriction p hp i hi hrange
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ i.left = (overlapOpenOver p hp).left := by
    have hfirst : Spec.map (CommRingCat.ofHom f.toRingHom) = (throughOverlapChart p hp i hi hrange).left := by
      have h0 :=
        (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ S
          (gaussianOverlapAlgebra p hp)).apply_symm_apply (throughOverlapChart p hp i hi hrange)
      exact congrArg (fun j => j.left) h0
    rw [hfirst]
    exact congrArg (fun j => j.left) (throughOverlapChart_comp p hp i hi hrange)
  have H : Spec.map (CommRingCat.ofHom ((overlapGenericAlgHom p hp).toRingHom.comp f.toRingHom)) ≫ i.left =
      compactPeriodGenericPoint .gaussian p hp := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h]
    exact overlapGenericRingHom_commutes_onScheme p hp
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono i.left).mp (H.trans hg.symm)))
  apply AlgHom.ext
  intro x
  exact RingHom.congr_fun hRing x

private def finiteOverChart :
    affineComplexTest (CommAlgCat.of ℂ (GaussianAffineRing p)) ⟶ compactPeriodOver .gaussian p hp :=
  Over.homMk (gF p hp) (compactGaussianAffineOpen_over_base p hp)

private def reciprocalOverChart :
    affineComplexTest (CommAlgCat.of ℂ (ReciprocalOpenRing .gaussian p)) ⟶ compactPeriodOver .gaussian p hp :=
  Over.homMk (gR p hp) (compactPeriodReciprocalOpen_over_base .gaussian p hp)

private theorem overlapRange_le_finite :
    Set.range (overlapOpenOver p hp).left ⊆ Set.range (gF p hp) := by
  intro x hx
  have hx' : x ∈ Set.range (gaussianChartOverlap_isAffineOpen p hp).fromSpec := hx
  rw [(gaussianChartOverlap_isAffineOpen p hp).range_fromSpec] at hx'
  exact hx'.1

private theorem overlapRange_le_reciprocal :
    Set.range (overlapOpenOver p hp).left ⊆ Set.range (gR p hp) := by
  intro x hx
  have hx' : x ∈ Set.range (gaussianChartOverlap_isAffineOpen p hp).fromSpec := hx
  rw [(gaussianChartOverlap_isAffineOpen p hp).range_fromSpec] at hx'
  exact hx'.2

def gaussianFiniteOverlapRestriction : GaussianAffineRing p →ₐ[ℂ] gaussianOverlapAlgebra p hp :=
  overlapRestriction p hp (finiteOverChart p hp) (compactGaussianAffineOpen_isOpenImmersion p hp)
    (overlapRange_le_finite p hp)

def gaussianReciprocalOverlapRestriction : ReciprocalOpenRing .gaussian p →ₐ[ℂ] gaussianOverlapAlgebra p hp :=
  overlapRestriction p hp (reciprocalOverChart p hp) (compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp)
    (overlapRange_le_reciprocal p hp)

theorem gaussianFiniteOverlapRestriction_comp_scheme :
    Spec.map (CommRingCat.ofHom (gaussianFiniteOverlapRestriction p hp).toRingHom) ≫
      compactGaussianAffineOpen p hp = (gaussianChartOverlap_isAffineOpen p hp).fromSpec := by
  have hmap :=
    (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ
      (CommAlgCat.of ℂ (GaussianAffineRing p)) (gaussianOverlapAlgebra p hp)).apply_symm_apply
      (throughOverlapChart p hp (finiteOverChart p hp) (compactGaussianAffineOpen_isOpenImmersion p hp)
        (overlapRange_le_finite p hp))
  change _ ≫ (finiteOverChart p hp).left = (overlapOpenOver p hp).left
  rw [show Spec.map (CommRingCat.ofHom (gaussianFiniteOverlapRestriction p hp).toRingHom) =
    (throughOverlapChart p hp (finiteOverChart p hp) (compactGaussianAffineOpen_isOpenImmersion p hp)
        (overlapRange_le_finite p hp)).left from congrArg (fun f => f.left) hmap]
  exact congrArg (fun f => f.left) (throughOverlapChart_comp p hp (finiteOverChart p hp)
    (compactGaussianAffineOpen_isOpenImmersion p hp) (overlapRange_le_finite p hp))

theorem gaussianReciprocalOverlapRestriction_comp_scheme :
    Spec.map (CommRingCat.ofHom (gaussianReciprocalOverlapRestriction p hp).toRingHom) ≫
      compactPeriodReciprocalOpen .gaussian p hp = (gaussianChartOverlap_isAffineOpen p hp).fromSpec := by
  have hmap :=
    (Foundations.Scheme.AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ
      (CommAlgCat.of ℂ (ReciprocalOpenRing .gaussian p)) (gaussianOverlapAlgebra p hp)).apply_symm_apply
      (throughOverlapChart p hp (reciprocalOverChart p hp)
        (compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp) (overlapRange_le_reciprocal p hp))
  change _ ≫ (reciprocalOverChart p hp).left = (overlapOpenOver p hp).left
  rw [show Spec.map (CommRingCat.ofHom (gaussianReciprocalOverlapRestriction p hp).toRingHom) =
    (throughOverlapChart p hp (reciprocalOverChart p hp) (compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp)
        (overlapRange_le_reciprocal p hp)).left from congrArg (fun f => f.left) hmap]
  exact congrArg (fun f => f.left) (throughOverlapChart_comp p hp (reciprocalOverChart p hp)
    (compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp) (overlapRange_le_reciprocal p hp))

theorem gaussianFiniteOverlapRestriction_generic :
    (overlapGenericAlgHom p hp).comp (gaussianFiniteOverlapRestriction p hp) =
      (affineToField p).restrictScalars ℂ :=
  overlapRestriction_generic p hp (finiteOverChart p hp) (compactGaussianAffineOpen_isOpenImmersion p hp)
    (overlapRange_le_finite p hp) _ (compactGaussianAffineOpen_generic p hp)

theorem gaussianReciprocalOverlapRestriction_generic :
    letI : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
    (overlapGenericAlgHom p hp).comp (gaussianReciprocalOverlapRestriction p hp) =
      reciprocalOpenToField .gaussian p := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  exact overlapRestriction_generic p hp (reciprocalOverChart p hp)
    (compactPeriodReciprocalOpen_isOpenImmersion .gaussian p hp) (overlapRange_le_reciprocal p hp) _
    (compactPeriodReciprocalOpen_generic .gaussian p hp)

#print axioms gaussianFiniteOverlapRestriction_generic
#print axioms gaussianReciprocalOverlapRestriction_generic

private theorem kaehlerChartPullback_add {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (x y : Ω[S⁄ℂ]) :
    kaehlerChartPullback f (x + y) = kaehlerChartPullback f x + kaehlerChartPullback f y := by
  simp [kaehlerChartPullback]

theorem kaehlerChartPullback_comp {S T V : Type} [CommRing S] [CommRing T] [CommRing V]
    [Algebra ℂ S] [Algebra ℂ T] [Algebra ℂ V] (f : S →ₐ[ℂ] T) (g : T →ₐ[ℂ] V) (x : Ω[S⁄ℂ]) :
    kaehlerChartPullback (g.comp f) x = kaehlerChartPullback g (kaehlerChartPullback f x) := by
  have h : x ∈ Submodule.span S (Set.range (KaehlerDifferential.D ℂ S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [kaehlerChartPullback_D, kaehlerChartPullback_D, kaehlerChartPullback_D, AlgHom.comp_apply]
  | zero => simp [kaehlerChartPullback]
  | add y z hy hz hY hZ => simp only [kaehlerChartPullback_add, hY, hZ]
  | smul a y hy hY => simp only [kaehlerChartPullback_smul, hY, AlgHom.comp_apply]

/-- The two genuine regular forms agree after restriction to the actual
scheme intersection, with no choice of a new representative of the field. -/
theorem gaussianFirstEigenforms_agree_on_overlap :
    kaehlerChartPullback (gaussianFiniteOverlapRestriction p hp) (gaussianFiniteFirstEigenform p hp) =
      kaehlerChartPullback (gaussianReciprocalOverlapRestriction p hp)
        (reciprocalFirstEigenform .gaussian p) := by
  let : Fact (Irreducible (coverPolynomial .gaussian p)) := ⟨coverPolynomial_irreducible .gaussian p hp⟩
  apply gaussianChartOverlap_kaehler_injective p hp
  simp only [← kaehlerChartPullback_comp, gaussianFiniteOverlapRestriction_generic,
    gaussianReciprocalOverlapRestriction_generic, gaussianFiniteFirstEigenform_toField,
    reciprocalFirstEigenform_toField]

#print axioms gaussianFiniteOverlapRestriction_comp_scheme
#print axioms gaussianReciprocalOverlapRestriction_comp_scheme
#print axioms gaussianFirstEigenforms_agree_on_overlap

#print axioms gaussianChartOverlap_kaehler_injective

#print axioms gaussianChartOverlap_isAffineOpen
#print axioms gaussianChartOverlap_genericPoint
#print axioms gaussianChartOverlap_isFractionRing

end

end MumfordUpstream.CyclicPeriodCompactCurve

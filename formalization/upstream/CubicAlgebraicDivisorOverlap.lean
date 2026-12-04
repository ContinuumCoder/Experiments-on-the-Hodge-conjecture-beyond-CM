import MumfordUpstream.CubicAlgebraicOverlapScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The two Cartier divisors have the same closed subscheme on the overlap -/

namespace MumfordUpstream.CubicAlgebraicDivisorOverlap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal MvPolynomial Opposite
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicOverlapEquations CubicAlgebraicOverlapScheme
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 550000 in
theorem kernelIdeal_openPullback {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (j : X' ⟶ X) (g : Y' ⟶ Y)
    [IsOpenImmersion g] [QuasiCompact f] (H : IsPullback f' j g f)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ g ⁻¹ᵁ U.1) :
    f'.ker.ideal V = Ideal.map (g.appLE U.1 V.1 h).hom (f.ker.ideal U) := by
  let W : Y.affineOpens := ⟨g ''ᵁ V.1, V.2.image_of_isOpenImmersion g⟩
  let E := g.appIso V.1
  let hW : W.1 ≤ U.1 := (g.image_mono h).trans (g.image_preimage_eq_opensRange_inf U.1 ▸ inf_le_right)
  let a : Γ(Y, U.1) ⟶ Γ(Y, W.1) := Y.presheaf.map (homOfLE hW).op
  let b : Γ(Y, W.1) →+* Γ(Y', V.1) := E.hom.hom
  let e : Γ(Y, W.1) ≃+* Γ(Y', V.1) := E.commRingCatIsoToRingEquiv
  have hN : g.appLE U.1 V.1 h ≫ E.inv = a := g.appLE_appIso_inv h
  have hA : g.appLE U.1 V.1 h = a ≫ E.hom := by
    apply (cancel_mono E.inv).mp
    exact hN.trans ((Category.assoc a E.hom E.inv).trans
      ((congrArg (a ≫ ·) E.hom_inv_id).trans (Category.comp_id a))).symm
  have hI : Ideal.map a.hom (f.ker.ideal U) = f.ker.ideal W :=
    f.ker.map_ideal (U := W) (V := U) hW
  have hK : f'.ker.ideal V = (f.ker.ideal W).comap e.symm :=
    AlgebraicGeometry.Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' j g H V
  have hE : (f.ker.ideal W).comap e.symm = Ideal.map b (f.ker.ideal W) := Ideal.comap_symm e
  have hC : Ideal.map b (Ideal.map a.hom (f.ker.ideal U)) =
      Ideal.map (a ≫ E.hom).hom (f.ker.ideal U) := Ideal.map_map a.hom b
  exact hK.trans (hE.trans ((congrArg (Ideal.map b) hI.symm).trans (hC.trans
    (congrArg (fun t : Γ(Y, U.1) ⟶ Γ(Y', V.1) => Ideal.map t.hom (f.ker.ideal U)) hA.symm))))

private theorem scaledOpen_eq_coordinateOpen (i : Fin 5) :
    scaledOpen i = (cubicCoordinateOpen overlapBase i).1 := by
  rw [scaledOpen, finiteGradedPullback_X, Proj.basicOpen_mul]
  have h : Proj.basicOpen overlapGrading (finiteScalingCoefficient i) = ⊤ := by
    apply top_unique
    intro q _
    change finiteScalingCoefficient i ∉ q.asHomogeneousIdeal.toIdeal
    intro hq
    exact q.isPrime.ne_top (q.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hq
      ((finiteCoordinateScales i).isUnit.map (C : overlapBase →+* MvPolynomial (Fin 5) overlapBase)))
  rw [h, top_inf_eq]

private def scaledAffine (i : Fin 5) : puncturedBaseModel.affineOpens :=
  ⟨scaledOpen i, (scaledOpen_eq_coordinateOpen i).symm ▸ (cubicCoordinateOpen overlapBase i).2⟩

abbrev chartDivisorScheme (A : CubicCoefficients ℂ) (j : Bool) := cubicChart (cubicChartForm A j)
abbrev chartDivisorInclusion (A : CubicCoefficients ℂ) (j : Bool) := cubicChartImmersion (cubicChartForm A j)
abbrev chartDivisorOverlapScheme (A : CubicCoefficients ℂ) (j : Bool) :=
  pullback (chartDivisorInclusion A j) (overlapToChart j)

def chartDivisorOverlapInclusion (A : CubicCoefficients ℂ) (j : Bool) :
    chartDivisorOverlapScheme A j ⟶ puncturedBaseModel :=
  pullback.snd (chartDivisorInclusion A j) (overlapToChart j)

def chartDivisorOverlapToChart (A : CubicCoefficients ℂ) (j : Bool) :
    chartDivisorOverlapScheme A j ⟶ chartDivisorScheme A j :=
  pullback.fst (chartDivisorInclusion A j) (overlapToChart j)

theorem chartDivisorOverlap_isPullback (A : CubicCoefficients ℂ) (j : Bool) :
    IsPullback (chartDivisorOverlapInclusion A j) (chartDivisorOverlapToChart A j)
      (overlapToChart j) (chartDivisorInclusion A j) :=
  (IsPullback.of_hasPullback (chartDivisorInclusion A j) (overlapToChart j)).flip

instance chartDivisorOverlapInclusion_closed (A : CubicCoefficients ℂ) (j : Bool) :
    IsClosedImmersion (chartDivisorOverlapInclusion A j) :=
  MorphismProperty.of_isPullback (chartDivisorOverlap_isPullback A j).flip inferInstance

instance chartDivisorOverlapToChart_open (A : CubicCoefficients ℂ) (j : Bool) :
    IsOpenImmersion (chartDivisorOverlapToChart A j) := by
  let : IsOpenImmersion (overlapToChart j) := by
    cases j
    · exact overlapToFinite_open
    · exact overlapToInfinity_open
  exact MorphismProperty.of_isPullback (chartDivisorOverlap_isPullback A j) inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem chartDivisorOverlap_sameKernel (A : CubicCoefficients ℂ) :
    (chartDivisorOverlapInclusion A false).ker = (chartDivisorOverlapInclusion A true).ker := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top scaledAffine
  · change (⨆ i, scaledOpen i) = ⊤
    simp only [scaledOpen_eq_coordinateOpen]
    exact MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := overlapBase)
  intro i
  let U := cubicCoordinateOpen chartBase i
  let V := scaledAffine i
  let h₀ : V.1 ≤ overlapToFinite ⁻¹ᵁ U.1 := by
    change scaledOpen i ≤ overlapToFinite ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1
    exact CubicAlgebraicOverlapScheme.scaledOpen_le_inverse i
  let h₁ : V.1 ≤ overlapToInfinity ⁻¹ᵁ U.1 := by
    change scaledOpen i ≤ overlapToInfinity ⁻¹ᵁ (cubicCoordinateOpen chartBase i).1
    exact (CubicAlgebraicOverlapScheme.scaledOpen_le_coordinate i).trans
      (CubicAlgebraicOverlapScheme.infinityOpen_le_inverse i)
  let f := chartDivisorInclusion A false
  let g := chartDivisorInclusion A true
  let x₀ := (chartDivisorOverlapInclusion A false).ker.ideal V
  let x₁ := (chartDivisorOverlapInclusion A true).ker.ideal V
  have e₀ : x₀ = Ideal.map (overlapToFinite.appLE U.1 V.1 h₀).hom (f.ker.ideal U) :=
    kernelIdeal_openPullback f (chartDivisorOverlapInclusion A false) (chartDivisorOverlapToChart A false)
      overlapToFinite (chartDivisorOverlap_isPullback A false) U V h₀
  have e₁ : x₁ = Ideal.map (overlapToInfinity.appLE U.1 V.1 h₁).hom (g.ker.ideal U) :=
    kernelIdeal_openPullback g (chartDivisorOverlapInclusion A true) (chartDivisorOverlapToChart A true)
      overlapToInfinity (chartDivisorOverlap_isPullback A true) U V h₁
  have hk₀ : f.ker.ideal U = Ideal.span {cubicChartEquation (CubicAlgebraicEquations.finiteHomogeneousCubic A) i} :=
    cubicChartImmersion_kernel (CubicAlgebraicEquations.finiteHomogeneousCubic A) i
  have hk₁ : g.ker.ideal U = Ideal.span {cubicChartEquation (CubicAlgebraicEquations.infinityHomogeneousCubic A) i} :=
    cubicChartImmersion_kernel (CubicAlgebraicEquations.infinityHomogeneousCubic A) i
  change x₀ = x₁
  rw [e₀, e₁, hk₀, hk₁, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  have hΓ : (overlapToInfinity.appLE U.1 V.1 h₁) =
    (overlapToInfinity.appLE U.1 (cubicCoordinateOpen overlapBase i).1
      (CubicAlgebraicOverlapScheme.infinityOpen_le_inverse i)) ≫
        puncturedBaseModel.presheaf.map (homOfLE (CubicAlgebraicOverlapScheme.scaledOpen_le_coordinate i)).op :=
    (Scheme.Hom.appLE_map _ _ _).symm
  rw [hΓ]
  exact samePrincipalIdealOnOverlap A i

private def kernelsComparison {X : Scheme.{0}} (p q : X.IdealSheafData) (h : p = q) :
    p.subscheme ≅ q.subscheme :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme h)

private theorem kernelsComparison_inclusion {X : Scheme.{0}} (p q : X.IdealSheafData) (h : p = q) :
    (kernelsComparison p q h).hom ≫ q.subschemeι = p.subschemeι := by
  subst q
  simp [kernelsComparison]

def closedImmersionsIso_of_sameKernel {X D D' : Scheme.{0}} (f : D ⟶ X) (g : D' ⟶ X)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker = g.ker) : D ≅ D' :=
  asIso f.toImage ≪≫ kernelsComparison f.ker g.ker h ≪≫ (asIso g.toImage).symm

@[reassoc]
theorem closedImmersionsIso_of_sameKernel_hom_inclusion {X D D' : Scheme.{0}} (f : D ⟶ X) (g : D' ⟶ X)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker = g.ker) :
    (closedImmersionsIso_of_sameKernel f g h).hom ≫ g = f := by
  let I := asIso g.toImage
  let E := kernelsComparison f.ker g.ker h
  have hg : I.inv ≫ g = g.imageι :=
    (congrArg (I.inv ≫ ·) g.toImage_imageι.symm).trans (Iso.inv_hom_id_assoc I _)
  change (f.toImage ≫ E.hom ≫ I.inv) ≫ g = f
  calc
    _ = f.toImage ≫ E.hom ≫ I.inv ≫ g := by simp only [Category.assoc]
    _ = f.toImage ≫ E.hom ≫ g.imageι := congrArg (f.toImage ≫ E.hom ≫ ·) hg
    _ = f.toImage ≫ f.imageι := congrArg (f.toImage ≫ ·) (kernelsComparison_inclusion _ _ h)
    _ = _ := f.toImage_imageι

def chartDivisorOverlapIso (A : CubicCoefficients ℂ) :
    chartDivisorOverlapScheme A false ≅ chartDivisorOverlapScheme A true :=
  closedImmersionsIso_of_sameKernel (chartDivisorOverlapInclusion A false) (chartDivisorOverlapInclusion A true)
    (chartDivisorOverlap_sameKernel A)

@[reassoc]
theorem chartDivisorOverlapIso_hom_inclusion (A : CubicCoefficients ℂ) :
    (chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapInclusion A true = chartDivisorOverlapInclusion A false :=
  closedImmersionsIso_of_sameKernel_hom_inclusion (chartDivisorOverlapInclusion A false)
    (chartDivisorOverlapInclusion A true) (chartDivisorOverlap_sameKernel A)

theorem overlapCubicForm_ne_zero (A : CubicCoefficients ℂ) :
    (overlapCubicForm A : MvPolynomial (Fin 5) overlapBase) ≠ 0 := by
  intro h
  apply CubicAlgebraicEquations.infinityHomogeneousCubic_ne_zero A
  apply MvPolynomial.map_injective (algebraMap chartBase overlapBase) Polynomial.toLaurent_injective
  exact h.trans (map_zero _).symm

theorem infinityOverlap_sameKernel_as_CubicForm (A : CubicCoefficients ℂ) :
    (chartDivisorOverlapInclusion A true).ker = (cubicChartImmersion (overlapCubicForm A)).ker := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (cubicCoordinateOpen overlapBase)
    (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := overlapBase))
  intro i
  let U := cubicCoordinateOpen chartBase i
  let V := cubicCoordinateOpen overlapBase i
  let g := chartDivisorInclusion A true
  calc
    _ = Ideal.map (overlapToInfinity.appLE U.1 V.1 (infinityOpen_le_inverse i)).hom (g.ker.ideal U) :=
      kernelIdeal_openPullback g (chartDivisorOverlapInclusion A true) (chartDivisorOverlapToChart A true)
        overlapToInfinity (chartDivisorOverlap_isPullback A true) U V (infinityOpen_le_inverse i)
    _ = Ideal.span {cubicChartEquation (overlapCubicForm A) i} := by
      rw [show g.ker.ideal U = Ideal.span {cubicChartEquation (CubicAlgebraicEquations.infinityHomogeneousCubic A) i} from
        cubicChartImmersion_kernel (CubicAlgebraicEquations.infinityHomogeneousCubic A) i]
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun t => Ideal.span {t}) (infinityChartEquation_localization A i)
    _ = _ := (cubicChartImmersion_kernel (overlapCubicForm A) i).symm

def infinityOverlapIsoCubicForm (A : CubicCoefficients ℂ) :
    chartDivisorOverlapScheme A true ≅ cubicChart (overlapCubicForm A) :=
  closedImmersionsIso_of_sameKernel (chartDivisorOverlapInclusion A true) (cubicChartImmersion (overlapCubicForm A))
    (infinityOverlap_sameKernel_as_CubicForm A)

@[reassoc]
theorem infinityOverlapIsoCubicForm_hom_inclusion (A : CubicCoefficients ℂ) :
    (infinityOverlapIsoCubicForm A).hom ≫ cubicChartImmersion (overlapCubicForm A) = chartDivisorOverlapInclusion A true :=
  closedImmersionsIso_of_sameKernel_hom_inclusion (chartDivisorOverlapInclusion A true)
    (cubicChartImmersion (overlapCubicForm A)) (infinityOverlap_sameKernel_as_CubicForm A)

#print axioms chartDivisorOverlap_sameKernel
#print axioms chartDivisorOverlapIso_hom_inclusion
#print axioms infinityOverlapIsoCubicForm_hom_inclusion

end

end MumfordUpstream.CubicAlgebraicDivisorOverlap

import MumfordUpstream.CubicProjectiveBaseDifferentials
import MumfordUpstream.CubicAlgebraicFormsModel
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ToSpecZero

/-! # Absolute Kähler bases on the literal opens of the ambient model -/

namespace MumfordUpstream.CubicProjectiveAbsoluteCharts

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Opposite
open CubicAlgebraicAmbient CubicProjectiveBaseTransition CubicProjectiveBaseDifferentials
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

section Transport

variable {A B : CommAlgCat.{0} ℂ} {I : Type} [Fintype I] [DecidableEq I]
variable (e : A ≃ₐ[ℂ] B) (b : Module.Basis I B Ω[B⁄ℂ])

private def transportCoordinates : Ω[A⁄ℂ] ≃ₗ[A] (I → A) := by
  let f : A ⟶ B := CommAlgCat.ofHom e.toAlgHom
  let g : B ⟶ A := CommAlgCat.ofHom e.symm.toAlgHom
  have hfg : f ≫ g = 𝟙 A := CommAlgCat.hom_ext (AlgHom.ext (fun x => e.symm_apply_apply x))
  have hgf : g ≫ f = 𝟙 B := CommAlgCat.hom_ext (AlgHom.ext (fun x => e.apply_symm_apply x))
  refine { toFun := fun v j => e.symm (b.equivFun (oneFormsMap f v) j)
           invFun := fun u => oneFormsMap g (b.equivFun.symm (fun j => e (u j)))
           left_inv := ?hl, right_inv := ?hr, map_add' := ?ha, map_smul' := ?hs }
  case hl =>
    intro v
    change oneFormsMap g (b.equivFun.symm (fun j => e (e.symm (b.equivFun (oneFormsMap f v) j)))) = v
    simp only [AlgEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, ← oneFormsMap_comp, hfg, oneFormsMap_id]
  case hr =>
    intro u
    funext j
    change e.symm (b.equivFun (oneFormsMap f (oneFormsMap g (b.equivFun.symm (fun k => e (u k))))) j) = u j
    simp only [← oneFormsMap_comp, hgf, oneFormsMap_id, LinearEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  case ha =>
    intro u v
    funext j
    simp only [map_add, Pi.add_apply]
  case hs =>
    intro c v
    funext j
    rw [oneFormsMap_smul, map_smul, Pi.smul_apply]
    change e.symm (e c * b.equivFun (oneFormsMap f v) j) = c * e.symm (b.equivFun (oneFormsMap f v) j)
    rw [map_mul, AlgEquiv.symm_apply_apply]

def transportKaehlerBasis : Module.Basis I A Ω[A⁄ℂ] := Module.Basis.ofEquivFun (transportCoordinates e b)

omit [DecidableEq I] in
private theorem transportCoordinates_symm_apply (u : I → A) :
    (transportCoordinates e b).symm u =
      oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom) (b.equivFun.symm (fun j => e (u j))) := rfl

theorem transportKaehlerBasis_apply (j : I) :
    transportKaehlerBasis e b j = oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom) (b j) := by
  let u : I → A := Pi.single j 1
  have hu : (fun k => e (u k)) = b.equivFun (b j) := by
    funext k
    rw [Module.Basis.equivFun_self]
    by_cases h : k = j
    · subst k
      simp [u]
    · simp [u, h, Ne.symm h]
  have hn : oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom) (b.equivFun.symm (fun k => e (u k))) =
      oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom) (b j) := by
    rw [hu, LinearEquiv.symm_apply_apply]
  simpa only [transportKaehlerBasis, Module.Basis.coe_ofEquivFun, transportCoordinates_symm_apply] using hn

end Transport

section Chart

variable (R : Type) [CommRing R] [Algebra ℂ R]

abbrev chartModelOverComplex : Over ProjectiveSpace.complexBase :=
  Over.mk (projectiveStructure R ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

abbrev homogeneousChart (i : Fin 5) : (Proj (gradedCoordinates R)).Opens :=
  MvPolynomialClosure.MvPolynomial.coordinateOpen (R := R) i

abbrev chartIndex (i : Fin 5) := {j : Fin 5 // j ≠ i}

abbrev absoluteChartRing (i : Fin 5) := (sectionAlgebras ℂ (chartModelOverComplex R)).obj (op (homogeneousChart R i))

private abbrev awayIso (i : Fin 5) :=
  Proj.basicOpenIsoAway (gradedCoordinates R) (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R i) one_pos

private def chartRingEquiv (i : Fin 5) : absoluteChartRing R i ≃+* MvPolynomial (chartIndex i) R :=
  (awayIso R i).commRingCatIsoToRingEquiv.symm.trans (SpaceChart.MvPolynomial.chartRingEquiv R i)

private theorem chartRingEquiv_constant (i : Fin 5) (c : ℂ) :
    chartRingEquiv R i (algebraMap ℂ (absoluteChartRing R i) c) = C (algebraMap ℂ R c) := by
  let g := gradedCoordinates R
  let q := (algebraMap R (g 0)).comp (algebraMap ℂ R)
  have hbase : (chartModelOverComplex R).hom = Proj.toSpecZero g ≫ Spec.map (CommRingCat.ofHom q) := by
    change (projectiveStructure R ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) = _
    unfold projectiveStructure MvPolynomialClosure.MvPolynomial.homogeneousProjπ
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hs := ToSpecZero.Proj_structure_section_square g q (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R i) one_pos
  rw [← hbase] at hs
  have h := ConcreteCategory.congr_hom hs c
  change (awayIso R i).inv (algebraMap ℂ (absoluteChartRing R i) c) =
    fromZeroRingHom g (Submonoid.powers (X i)) (q c) at h
  have hc : fromZeroRingHom g (Submonoid.powers (X i)) (q c) =
      SpaceChart.MvPolynomial.awayConst R i (algebraMap ℂ R c) := by
    apply HomogeneousLocalization.val_injective
    rw [SpaceChart.MvPolynomial.val_awayConst]
    rfl
  change SpaceChart.MvPolynomial.chartRingEquiv R i ((awayIso R i).inv (algebraMap ℂ (absoluteChartRing R i) c)) = _
  rw [h, hc]
  change SpaceChart.MvPolynomial.dehomogenizeAt R i (SpaceChart.MvPolynomial.awayConst R i (algebraMap ℂ R c)) = _
  rw [SpaceChart.MvPolynomial.awayConst, SpaceChart.MvPolynomial.dehomogenizeAt_mk,
    SpaceChart.MvPolynomial.dehomogenizeAux_C]

/-- Affine standard-chart coordinates retain the absolute complex algebra
structure induced by the actual model's structure morphism. -/
def absoluteChartAlgEquiv (i : Fin 5) : absoluteChartRing R i ≃ₐ[ℂ] MvPolynomial (chartIndex i) R where
  toRingEquiv := chartRingEquiv R i
  commutes' := chartRingEquiv_constant R i

abbrev fiberCoordinate (i j : Fin 5) : absoluteChartRing R i :=
  CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := R) i j

theorem absoluteChartAlgEquiv_coordinate (i : Fin 5) (j : chartIndex i) :
    absoluteChartAlgEquiv R i (fiberCoordinate R i j) = X j := by
  change absoluteChartAlgEquiv R i (CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := R) i j) = _
  rw [CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation_of_ne i j j.property]
  change SpaceChart.MvPolynomial.chartRingEquiv R i ((awayIso R i).commRingCatIsoToRingEquiv.symm
    ((awayIso R i).commRingCatIsoToRingEquiv (SpaceChart.MvPolynomial.awayVar R i j))) = _
  rw [RingEquiv.symm_apply_apply, SpaceChart.MvPolynomial.chartRingEquiv_apply_awayVar]

abbrev relativeOverBase : Over (Spec (CommRingCat.of R)) := Over.mk (projectiveStructure R)

def baseValue (U : (Proj (gradedCoordinates R)).Opens) (t : R) : Γ(Proj (gradedCoordinates R), U) :=
  sectionBaseMap R (relativeOverBase R) U t

omit [Algebra ℂ R] in
theorem baseValue_restrict (t : R) {U V : (Proj (gradedCoordinates R)).Opens} (h : V ≤ U) :
    (Proj (gradedCoordinates R)).presheaf.map (homOfLE h).op (baseValue R U t) = baseValue R V t :=
  sectionBaseMap_naturality R (relativeOverBase R) (homOfLE h).op t

theorem absoluteChartAlgEquiv_baseValue (i : Fin 5) (t : R) :
    absoluteChartAlgEquiv R i (baseValue R (homogeneousChart R i) t) = C t := by
  let g := gradedCoordinates R
  let q := algebraMap R (g 0)
  have hs := ToSpecZero.Proj_structure_section_square g q (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one R i) one_pos
  have h := ConcreteCategory.congr_hom hs t
  change (awayIso R i).inv (baseValue R (homogeneousChart R i) t) =
    fromZeroRingHom g (Submonoid.powers (X i)) (q t) at h
  have hc : fromZeroRingHom g (Submonoid.powers (X i)) (q t) = SpaceChart.MvPolynomial.awayConst R i t := by
    apply HomogeneousLocalization.val_injective
    rw [SpaceChart.MvPolynomial.val_awayConst]
    rfl
  change SpaceChart.MvPolynomial.chartRingEquiv R i ((awayIso R i).inv (baseValue R (homogeneousChart R i) t)) = _
  rw [h, hc]
  change SpaceChart.MvPolynomial.dehomogenizeAt R i (SpaceChart.MvPolynomial.awayConst R i t) = _
  rw [SpaceChart.MvPolynomial.awayConst, SpaceChart.MvPolynomial.dehomogenizeAt_mk,
    SpaceChart.MvPolynomial.dehomogenizeAux_C]

end Chart

set_option maxHeartbeats 750000 in
def affineAmbientAbsoluteBasis (i : Fin 5) :
    Module.Basis (chartIndex i ⊕ Unit) (absoluteChartRing chartBase i) Ω[absoluteChartRing chartBase i⁄ℂ] :=
  transportKaehlerBasis (A := absoluteChartRing chartBase i)
    (B := CommAlgCat.of ℂ (affineCoordinateRing (chartIndex i)))
    (absoluteChartAlgEquiv chartBase i) (affineAbsoluteBasis (chartIndex i))

set_option maxHeartbeats 750000 in
def puncturedAmbientAbsoluteBasis (i : Fin 5) :
    Module.Basis (chartIndex i ⊕ Unit) (absoluteChartRing overlapBase i) Ω[absoluteChartRing overlapBase i⁄ℂ] :=
  transportKaehlerBasis (A := absoluteChartRing overlapBase i)
    (B := CommAlgCat.of ℂ (puncturedCoordinateRing (chartIndex i)))
    (absoluteChartAlgEquiv overlapBase i) (puncturedAbsoluteBasis (chartIndex i))

private theorem verticalDifferentialTransport (R : Type) [CommRing R] [Algebra ℂ R]
    (i : Fin 5) (j : chartIndex i) :
    let A := absoluteChartRing R i
    let f := CommAlgCat.ofHom (absoluteChartAlgEquiv R i).symm.toAlgHom
    oneFormsMap f (KaehlerDifferential.D ℂ (MvPolynomial (chartIndex i) R) (X j)) =
      KaehlerDifferential.D ℂ A (fiberCoordinate R i j) := by
  dsimp only
  rw [oneFormsMap_D]
  apply congrArg (KaehlerDifferential.D ℂ (absoluteChartRing R i))
  let E := absoluteChartAlgEquiv R i
  change E.symm (X j) = fiberCoordinate R i j
  exact E.injective ((E.apply_symm_apply _).trans (absoluteChartAlgEquiv_coordinate R i j).symm)

private theorem baseDifferentialTransport (R : Type) [CommRing R] [Algebra ℂ R]
    (i : Fin 5) (t : R) :
    let A := absoluteChartRing R i
    let f := CommAlgCat.ofHom (absoluteChartAlgEquiv R i).symm.toAlgHom
    oneFormsMap f (KaehlerDifferential.D ℂ (MvPolynomial (chartIndex i) R) (C t)) =
      KaehlerDifferential.D ℂ A (baseValue R (homogeneousChart R i) t) := by
  dsimp only
  rw [oneFormsMap_D]
  apply congrArg (KaehlerDifferential.D ℂ (absoluteChartRing R i))
  let E := absoluteChartAlgEquiv R i
  change E.symm (C t) = baseValue R (homogeneousChart R i) t
  exact E.injective ((E.apply_symm_apply _).trans (absoluteChartAlgEquiv_baseValue R i t).symm)

set_option backward.isDefEq.respectTransparency false in
theorem affineAmbientAbsoluteBasis_vertical (i : Fin 5) (j : chartIndex i) :
    affineAmbientAbsoluteBasis i (.inl j) =
      KaehlerDifferential.D ℂ (absoluteChartRing chartBase i) (fiberCoordinate chartBase i j) := by
  rw [affineAmbientAbsoluteBasis, transportKaehlerBasis_apply, affineAbsoluteBasis_apply, flattenPolynomial_vertical]
  exact verticalDifferentialTransport chartBase i j

set_option backward.isDefEq.respectTransparency false in
theorem affineAmbientAbsoluteBasis_base (i : Fin 5) :
    affineAmbientAbsoluteBasis i (.inr ()) = KaehlerDifferential.D ℂ (absoluteChartRing chartBase i)
      (baseValue chartBase (homogeneousChart chartBase i) Polynomial.X) := by
  rw [affineAmbientAbsoluteBasis, transportKaehlerBasis_apply, affineAbsoluteBasis_apply, flattenPolynomial_base]
  exact baseDifferentialTransport chartBase i Polynomial.X

set_option backward.isDefEq.respectTransparency false in
theorem puncturedAmbientAbsoluteBasis_vertical (i : Fin 5) (j : chartIndex i) :
    puncturedAmbientAbsoluteBasis i (.inl j) =
      KaehlerDifferential.D ℂ (absoluteChartRing overlapBase i) (fiberCoordinate overlapBase i j) := by
  rw [puncturedAmbientAbsoluteBasis, transportKaehlerBasis_apply, puncturedAbsoluteBasis_vertical]
  exact verticalDifferentialTransport overlapBase i j

set_option backward.isDefEq.respectTransparency false in
theorem puncturedAmbientAbsoluteBasis_base (i : Fin 5) :
    puncturedAmbientAbsoluteBasis i (.inr ()) = KaehlerDifferential.D ℂ (absoluteChartRing overlapBase i)
      (baseValue overlapBase (homogeneousChart overlapBase i) (LaurentPolynomial.T 1)) := by
  rw [puncturedAmbientAbsoluteBasis, transportKaehlerBasis_apply, puncturedAbsoluteBasis_base]
  exact baseDifferentialTransport overlapBase i (LaurentPolynomial.T 1)

#print axioms absoluteChartAlgEquiv
#print axioms affineAmbientAbsoluteBasis
#print axioms puncturedAmbientAbsoluteBasis
#print axioms affineAmbientAbsoluteBasis_vertical
#print axioms affineAmbientAbsoluteBasis_base
#print axioms puncturedAmbientAbsoluteBasis_vertical
#print axioms puncturedAmbientAbsoluteBasis_base

end

end MumfordUpstream.CubicProjectiveAbsoluteCharts

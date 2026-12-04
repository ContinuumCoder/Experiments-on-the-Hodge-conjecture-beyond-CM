import MumfordUpstream.CubicProjectiveEulerCharts
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.OpenSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames

/-! # Algebraic exterior forms on the standard projective charts -/

namespace MumfordUpstream.CubicProjectiveForms

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Opposite
open CubicProjectiveKoszul CubicProjectiveEulerCharts
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveFourOver : Over ProjectiveSpace.complexBase := Over.mk (ProjectiveSpace.projectiveSpaceToBase 4)

abbrev chartAffineOver (i : Fin 5) : Over ProjectiveSpace.complexBase :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartPolynomial i))))

private abbrev chartRingIso (i : Fin 5) := (SpaceChart.MvPolynomial.chartRingEquiv ℂ i).toCommRingCatIso
private abbrev openIso (i : Fin 5) :=
  Proj.basicOpenIsoSpec (ProjectiveSpace.projectiveGrading 4) (X i)
    (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos

/-- The polynomial chart scheme is isomorphic to the actual standard open. -/
def affineChartIso (i : Fin 5) : (chartAffineOver i).left ≅ (chart i).toScheme :=
  Scheme.Spec.mapIso (chartRingIso i).op ≪≫ (openIso i).symm

theorem affineChartIso_comp_toBase (i : Fin 5) :
    (affineChartIso i).hom ≫ (chart i).ι ≫ projectiveFourOver.hom = (chartAffineOver i).hom := by
  change (Spec.map (chartRingIso i).hom ≫ (openIso i).inv) ≫
    (chart i).ι ≫ ProjectiveSpace.projectiveSpaceToBase 4 = _
  have ho : (openIso i).inv ≫ (chart i).ι = Proj.awayι (ProjectiveSpace.projectiveGrading 4) (X i)
      (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one ℂ i) one_pos := rfl
  rw [Category.assoc, ← Category.assoc (openIso i).inv, ho,
    ProjectiveSpace.projectiveSpaceToBase_chart, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of (ChartPolynomial i) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (SpaceChart.MvPolynomial.chartRingEquiv ℂ i)
    ((fromZeroRingHom (ProjectiveSpace.projectiveGrading 4) (Submonoid.powers (X i)))
      (ProjectiveSpace.degreeZeroConstants 4 c)) = C c
  have hc : (fromZeroRingHom (ProjectiveSpace.projectiveGrading 4) (Submonoid.powers (X i)))
      (ProjectiveSpace.degreeZeroConstants 4 c) = SpaceChart.MvPolynomial.awayConst ℂ i c := by
    apply HomogeneousLocalization.val_injective
    rw [SpaceChart.MvPolynomial.val_awayConst]
    rfl
  rw [hc]
  change SpaceChart.MvPolynomial.dehomogenizeAt ℂ i (SpaceChart.MvPolynomial.awayConst ℂ i c) = C c
  rw [SpaceChart.MvPolynomial.awayConst, SpaceChart.MvPolynomial.dehomogenizeAt_mk,
    SpaceChart.MvPolynomial.dehomogenizeAux_C]

def affineChartEmbedding (i : Fin 5) : chartAffineOver i ⟶ projectiveFourOver :=
  Over.homMk ((affineChartIso i).hom ≫ (chart i).ι)
    (by rw [Category.assoc]; exact affineChartIso_comp_toBase i)

instance affineChartEmbedding_open (i : Fin 5) : IsOpenImmersion (affineChartEmbedding i).left := by
  change IsOpenImmersion ((affineChartIso i).hom ≫ (chart i).ι)
  infer_instance

/-- The complex algebra of global sections on a polynomial chart. -/
def affineChartSectionAlgEquiv (i : Fin 5) : Affine.ExteriorRestrictions.globalCoordinateAlgebra (chartAffineOver i)
    ≃ₐ[ℂ] ChartPolynomial i where
  toRingEquiv := (Scheme.ΓSpecIso (CommRingCat.of (ChartPolynomial i))).commRingCatIsoToRingEquiv
  commutes' c := by
    let f := CommRingCat.ofHom (algebraMap ℂ (ChartPolynomial i))
    have h := Scheme.ΓSpecIso_naturality f
    have he : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Spec.map f).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (ChartPolynomial i))).hom = f := by
      rw [h, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom he c

theorem affineChart_isStandardSmooth (i : Fin 5) :
    Algebra.IsStandardSmooth ℂ (Affine.ExteriorRestrictions.globalCoordinateAlgebra (chartAffineOver i)) :=
  Algebra.IsStandardSmooth.of_algEquiv (affineChartSectionAlgEquiv i).symm

private abbrev chartSectionAlgebra (i : Fin 5) := Affine.ExteriorRestrictions.globalCoordinateAlgebra (chartAffineOver i)

private def kaehlerCoordinates {A : CommAlgCat.{0} ℂ} {I : Type} [Fintype I] [DecidableEq I]
    (e : A ≃ₐ[ℂ] MvPolynomial I ℂ) : Ω[A⁄ℂ] ≃ₗ[A] (I → A) := by
  let B := CommAlgCat.of ℂ (MvPolynomial I ℂ)
  let f : A ⟶ B := CommAlgCat.ofHom e.toAlgHom
  let g : B ⟶ A := CommAlgCat.ofHom e.symm.toAlgHom
  let b := KaehlerDifferential.mvPolynomialBasis ℂ I
  have hfg : f ≫ g = 𝟙 A := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact e.symm_apply_apply x
  have hgf : g ≫ f = 𝟙 B := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact e.apply_symm_apply x
  refine { toFun := fun v j => e.symm (b.equivFun (oneFormsMap f v) j)
           invFun := fun u => oneFormsMap g (b.equivFun.symm (fun j => e (u j)))
           left_inv := ?hleft, right_inv := ?hright, map_add' := ?hadd, map_smul' := ?hsmul }
  case hleft =>
    intro v
    change oneFormsMap g (b.equivFun.symm (fun j => e (e.symm (b.equivFun (oneFormsMap f v) j)))) = v
    simp only [AlgEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, ← oneFormsMap_comp, hfg, oneFormsMap_id]
  case hright =>
    intro u
    funext j
    change e.symm (b.equivFun (oneFormsMap f (oneFormsMap g (b.equivFun.symm (fun k => e (u k))))) j) = u j
    simp only [← oneFormsMap_comp, hgf, oneFormsMap_id, LinearEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  case hadd =>
    intro u v
    funext j
    simp only [map_add, Pi.add_apply]
  case hsmul =>
    intro c v
    funext j
    rw [oneFormsMap_smul, map_smul, Pi.smul_apply]
    change e.symm (e c * b.equivFun (oneFormsMap f v) j) = c * e.symm (b.equivFun (oneFormsMap f v) j)
    rw [map_mul, AlgEquiv.symm_apply_apply]

private theorem kaehlerCoordinates_symm_apply {A : CommAlgCat.{0} ℂ} {I : Type} [Fintype I] [DecidableEq I]
    (e : A ≃ₐ[ℂ] MvPolynomial I ℂ) (u : I → A) :
    (kaehlerCoordinates e).symm u = oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom)
      ((KaehlerDifferential.mvPolynomialBasis ℂ I).equivFun.symm (fun j => e (u j))) := rfl

/-- Differentials of the native affine coordinates in their stable order. -/
def transportedPolynomialKaehlerBasis {A : CommAlgCat.{0} ℂ} {I : Type} [Fintype I] [DecidableEq I]
    (e : A ≃ₐ[ℂ] MvPolynomial I ℂ) : Module.Basis I A Ω[A⁄ℂ] :=
  Module.Basis.ofEquivFun (kaehlerCoordinates e)

set_option maxHeartbeats 800000 in
theorem transportedPolynomialKaehlerBasis_apply {A : CommAlgCat.{0} ℂ} {I : Type}
    [Fintype I] [DecidableEq I] (e : A ≃ₐ[ℂ] MvPolynomial I ℂ) (j : I) :
    transportedPolynomialKaehlerBasis e j = KaehlerDifferential.D ℂ A (e.symm (X j)) := by
  let b := KaehlerDifferential.mvPolynomialBasis ℂ I
  let u : I → A := Pi.single j 1
  have h : (fun k => e (u k)) = b.equivFun (b j) := by
    funext k
    rw [Module.Basis.equivFun_self]
    by_cases hkj : k = j
    · subst k
      simp [u]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [u, hkj, hjk]
  have hform : oneFormsMap (CommAlgCat.ofHom e.symm.toAlgHom)
      (b.equivFun.symm (fun k => e (u k))) = KaehlerDifferential.D ℂ A (e.symm (X j)) := by
    rw [h, LinearEquiv.symm_apply_apply]
    rw [KaehlerDifferential.mvPolynomialBasis_apply]
    exact oneFormsMap_D (CommAlgCat.ofHom e.symm.toAlgHom) (X j)
  simpa only [transportedPolynomialKaehlerBasis, Module.Basis.coe_ofEquivFun, kaehlerCoordinates_symm_apply] using hform

def affineChartKaehlerBasis (i : Fin 5) : Module.Basis (ChartIndex i) (chartSectionAlgebra i)
    Ω[chartSectionAlgebra i⁄ℂ] :=
  transportedPolynomialKaehlerBasis (affineChartSectionAlgEquiv i)

theorem affineChartKaehlerBasis_apply (i : Fin 5) (j : ChartIndex i) :
    affineChartKaehlerBasis i j =
      KaehlerDifferential.D ℂ (chartSectionAlgebra i) ((affineChartSectionAlgEquiv i).symm (X j)) :=
  transportedPolynomialKaehlerBasis_apply (affineChartSectionAlgEquiv i) j

/-- The native restriction of the global exterior-form sheaf to the
chosen polynomial chart. -/
def affineChartExteriorIso (i : Fin 5) (q : ℕ) :
    (Scheme.Modules.restrictFunctor (affineChartEmbedding i).left).obj
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver q) ≅
        Exterior.ModuleSheaf.exteriorFormsModuleSheaf (chartAffineOver i) q :=
  Exterior.OpenSheaf.exteriorOpenSheafIso (affineChartEmbedding i) q

def affineChartExteriorFrame (i : Fin 5) (q : ℕ) :
    SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) (Set.powersetCard (ChartIndex i) q) ≅
        (Scheme.Modules.restrictFunctor (affineChartEmbedding i).left).obj
          (Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver q) := by
  let : IsAffine (chartAffineOver i).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartPolynomial i))))
  exact Affine.ExteriorQuasicoherent.affineExteriorFreeIso (chartAffineOver i) (affineChartKaehlerBasis i) q ≪≫
    (affineChartExteriorIso i q).symm

#print axioms affineChartIso_comp_toBase
#print axioms affineChartSectionAlgEquiv
#print axioms affineChartExteriorIso
#print axioms affineChartExteriorFrame
#print axioms affineChartKaehlerBasis_apply

end

end MumfordUpstream.CubicProjectiveForms

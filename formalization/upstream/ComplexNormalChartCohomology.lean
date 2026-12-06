import MumfordUpstream.LogarithmicMeridianThom
import MumfordUpstream.RelativeBettiCoefficientExtension
import OAI.AlgebraicGeometry.CycleClass.Geometric.NormalChartPurity

/-! Ordinary complex Betti cohomology of the punctured chart of a smooth
complex divisor, with the logarithmic generator in degree one. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory CategoryTheory.Limits Set
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.RelativeBettiCoefficientExtension
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev B := TopCat.of ℂ
private abbrev U : Set B := {0}ᶜ
private abbrev A (n : ℕ) := relativeSingularCohomology Q B U n

private theorem rationalPlaneNormal_isZero (n : ℕ) (hn : n ≠ 2) : IsZero (A n) :=
  finiteComplexLocalCohomology_isZero ℂ n (by simpa only [Module.finrank_self,mul_one] using hn)

private theorem rationalPlaneNormal_finite (n : ℕ) : Module.Finite ℚ (A n) := by
  by_cases hn : n = 2
  · subst n
    let e := WindingResidue.Constructions.ExponentialCocycle.planeNormalIso
    exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.toLinearEquiv.symm.surjective
  · let : Subsingleton (A n) := ModuleCat.subsingleton_of_isZero (rationalPlaneNormal_isZero n hn)
    exact Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] A n) (fun x => ⟨0,Subsingleton.elim _ _⟩)

private theorem complexPlaneNormal_isZero (n : ℕ) (hn : n ≠ 2) :
    IsZero (relativeSingularCohomology C B U n) := by
  let : Subsingleton (A n) := ModuleCat.subsingleton_of_isZero (rationalPlaneNormal_isZero n hn)
  let : Module.Finite ℚ (A n) := rationalPlaneNormal_finite n
  let e := relativeCohomologyCoefficientEquiv ℂ B U n
  exact ModuleCat.isZero_iff_subsingleton.mpr e.symm.injective.subsingleton

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x)

private theorem rationalChartNormal_finite (n : ℕ) : Module.Finite ℚ (P.relativeCohomology Q n) := by
  let : Module.Finite ℚ (A n) := rationalPlaneNormal_finite n
  let e := (P.relativeCohomologyIso n).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- Pullback along the literal normal coordinate identifies relative
complex cohomology in each degree with that of the punctured normal line. -/
theorem normalChartComplexRelativePullback_isIso (n : ℕ) : IsIso (P.normalCohomologyMap C n) := by
  let W := TopCat.of P.neighborhood
  let V := P.relativeComplement
  let : Module.Finite ℚ (A n) := rationalPlaneNormal_finite n
  let : Module.Finite ℚ (P.relativeCohomology Q n) := rationalChartNormal_finite P n
  let a := relativeCohomologyCoefficientEquiv ℂ B U n
  let b := relativeCohomologyCoefficientEquiv ℂ W V n
  let e := (P.relativeCohomologyIso n).toLinearEquiv
  let g := a.symm.trans ((LinearEquiv.baseChange ℚ ℂ _ _ e).trans b)
  have h (v : P.relativeCohomology C n) : (P.normalCohomologyMap C n) (g.symm v) = v := by
    obtain ⟨z,rfl⟩ := b.surjective v
    change (P.normalCohomologyMap C n)
      (a ((LinearEquiv.baseChange ℚ ℂ _ _ e).symm (b.symm (b z)))) = b z
    rw [b.symm_apply_apply]
    change relativeSingularCohomologyMap C P.normalCoordinate P.normalCoordinate_mapsTo n
      (relativeCohomologyCoefficientMap ℂ B U n ((LinearEquiv.baseChange ℚ ℂ _ _ e).symm z)) = b z
    rw [relativeCohomologyCoefficientMap_naturality]
    change b (((P.normalCohomologyMap Q n).hom.baseChange ℂ)
      ((LinearEquiv.baseChange ℚ ℂ _ _ e).symm z)) = b z
    have he : (P.normalCohomologyMap Q n).hom = e.toLinearMap :=
      congrArg ModuleCat.Hom.hom (P.relativeCohomologyIso_hom n).symm
    rw [he]
    exact congrArg b ((LinearEquiv.baseChange ℚ ℂ _ _ e).apply_symm_apply z)
  rw [ConcreteCategory.isIso_iff_bijective]
  have hg : (fun v => (P.normalCohomologyMap C n) v) = g := by
    funext v
    simpa only [g.symm_apply_apply] using h (g v)
  change Function.Bijective (fun v => (P.normalCohomologyMap C n) v)
  rw [hg]
  exact g.bijective

private theorem normalChart_contractible : ContractibleSpace P.neighborhood := by
  let : ContractibleSpace (Metric.ball (0 : E) P.radius) := Metric.contractibleSpace_ball P.radius_pos
  let : ContractibleSpace (Metric.ball (0 : ℂ) P.radius) := Metric.contractibleSpace_ball P.radius_pos
  exact P.homeomorph.contractibleSpace_iff.mpr inferInstance

private def puncturedPlaneConnecting (n : ℕ) (hn : 0 < n) :
    Basic.singularCohomology C (TopCat.of U) n ≅ relativeSingularCohomology C B U (n + 1) :=
  relativeCohomologyConnectingIso C B U n
    (Contractible.isZero_singularCohomology_of_contractible C B n (by omega))
    (Contractible.isZero_singularCohomology_of_contractible C B (n + 1) (by omega))

private def normalChartConnecting (n : ℕ) (hn : 0 < n) :
    Basic.singularCohomology C (TopCat.of P.relativeComplement) n ≅ P.relativeCohomology C (n + 1) := by
  let : ContractibleSpace P.neighborhood := normalChart_contractible P
  exact relativeCohomologyConnectingIso C (TopCat.of P.neighborhood) P.relativeComplement n
    (Contractible.isZero_singularCohomology_of_contractible C (TopCat.of P.neighborhood) n (by omega))
    (Contractible.isZero_singularCohomology_of_contractible C (TopCat.of P.neighborhood) (n + 1) (by omega))

/-- The actual normal-coordinate pullback on positive degree cohomology
of the local complement is an isomorphism. -/
def normalChartComplexComplementIso (n : ℕ) (hn : 0 < n) :
    Basic.singularCohomology C (TopCat.of U) n ≅
      Basic.singularCohomology C (TopCat.of P.relativeComplement) n :=
  puncturedPlaneConnecting n hn ≪≫
    (@asIso _ _ _ _ (P.normalCohomologyMap C (n+1)) (normalChartComplexRelativePullback_isIso P (n+1))) ≪≫
    (normalChartConnecting P n hn).symm

theorem normalChartComplexComplementIso_hom (n : ℕ) (hn : 0 < n) :
    (normalChartComplexComplementIso P n hn).hom =
      Functor.singularCohomologyPullback C (subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo) n := by
  let e := normalChartConnecting P n hn
  apply (cancel_mono e.hom).mp
  change ((puncturedPlaneConnecting n hn).hom ≫ (P.normalCohomologyMap C (n+1) ≫ e.inv)) ≫ e.hom =
    Functor.singularCohomologyPullback C (subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo) n ≫ e.hom
  simp only [Category.assoc,e.inv_hom_id,Category.comp_id]
  exact relativeCohomologyConnecting_naturality C P.normalCoordinate P.normalCoordinate_mapsTo n

/-- The regular complement of the divisor in an actual normal chart has
zero complex cohomology in all degrees above one. -/
theorem normalChartComplexComplement_isZero (n : ℕ) (hn : 1 < n) :
    IsZero (Basic.singularCohomology C (TopCat.of P.relativeComplement) n) :=
  ((puncturedPlaneConnecting n (by omega)).isZero_iff.mpr (complexPlaneNormal_isZero (n+1) (by omega))).of_iso
    (normalChartComplexComplementIso P n (by omega)).symm

/-- Degree-one ordinary complex cohomology of the actual normal complement
is the line generated by the pullback of the normalized logarithmic form. -/
def normalChartComplexMeridianIso :
    ℂ ≃ₗ[ℂ] Basic.singularCohomology C (TopCat.of P.relativeComplement) 1 :=
  normalizedMeridianBettiIso.trans (normalChartComplexComplementIso P 1 (by decide)).toLinearEquiv

theorem normalChartComplexMeridianIso_apply (z : ℂ) :
    normalChartComplexMeridianIso P z =
      z • Functor.singularCohomologyPullback C
        (subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo) 1 normalizedMeridianBettiClass := by
  change (normalChartComplexComplementIso P 1 (by decide)).hom (normalizedMeridianBettiIso z) = _
  rw [normalizedMeridianBettiIso_apply,map_smul,normalChartComplexComplementIso_hom]

/-- The complex relative cohomology of the normal line in degree two
is generated by the boundary of its normalized meridian class. -/
def complexPlaneNormalLineIso :
    ModuleCat.of ℂ ℂ ≅ relativeSingularCohomology C B U 2 :=
  normalizedMeridianBettiIso.toModuleIso ≪≫ puncturedPlaneConnecting 1 (by decide)

#print axioms normalChartComplexRelativePullback_isIso
#print axioms normalChartComplexComplementIso_hom
#print axioms normalChartComplexComplement_isZero
#print axioms normalChartComplexMeridianIso_apply
#print axioms complexPlaneNormalLineIso

end
end MumfordUpstream.ComplexNormalChartCohomology

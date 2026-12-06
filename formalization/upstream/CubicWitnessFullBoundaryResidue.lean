import MumfordUpstream.CubicWitnessAffineCrossingCharts
import MumfordUpstream.AlgebraicAffineCrossingDescent
import MumfordUpstream.AlgebraicAffineCrossingBoundaryUnit

/-! The pointed Newton residue chart carries the entire exceptional
equation after inverting the boundary components absent at the point. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory MvPolynomial
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

theorem etaleBoundaryCoordinates_fullBoundary (a : Fin 29) (y : Fin 5 → ℂ)
    (P : ChartPolynomials) (h : EtaleBoundaryCoordinates y P) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (n : ℕ)
      (φ : ChartPolynomials →+* T) (c : AffineCrossingData T (BoundaryChartIndices y n))
      (η : T →+* ℂ),
        IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧ (∀ x : ℂ, φ (C x) = algebraMap ℂ T x) ∧
        c.g = φ P ∧ c.t = φ (chartExceptionalEquation a) ∧
        ∀ p : ChartPolynomials, η (φ p) = eval y p := by
  obtain ⟨i,_,f,n,c,η,hg,ht,_,hη⟩ := etaleBoundaryCoordinates_affineCrossingData_contains y P
    (exceptionalBoundaryThrough a y) h
  let R : Type := Localization.Away f
  let r : R := algebraMap ChartPolynomials R (exceptionalBoundaryAway a y)
  let T : Type := Localization.Away r
  let L : R →+* T := algebraMap R T
  let eℂ : ℂ →+* T := algebraMap ℂ T
  let φ : ChartPolynomials →+* T := L.comp (algebraMap ChartPolynomials R)
  let S := DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P
  let : Algebra.Etale R T := Algebra.Etale.of_isLocalizationAway r
  let j₀ := CommRingCat.ofHom (R := ChartPolynomials) (S := S) (algebraMap ChartPolynomials S)
  let j₁ := CommRingCat.ofHom (R := S) (S := R) (algebraMap S R)
  let j₂ := CommRingCat.ofHom (R := R) (S := T) L
  let j := CommRingCat.ofHom (R := ChartPolynomials) (S := T) φ
  have hφ : IsOpenImmersion (Spec.map j) := by
    have hj : j = (j₀ ≫ j₁) ≫ j₂ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      change L (algebraMap ChartPolynomials R p) = L (algebraMap S R (algebraMap ChartPolynomials S p))
      rw [IsScalarTower.algebraMap_apply ChartPolynomials S R]
    rw [hj, Spec.map_comp, Spec.map_comp]
    let : IsOpenImmersion (Spec.map j₀) := inferInstanceAs
      (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ChartPolynomials (Localization.Away (pderiv i P))))))
    let : IsOpenImmersion (Spec.map j₁) := inferInstanceAs
      (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))))
    let : IsOpenImmersion (Spec.map j₂) := inferInstanceAs
      (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))
    infer_instance
  have hℂ (x : ℂ) : φ (C x) = eℂ x :=
    (congrArg L (IsScalarTower.algebraMap_apply ℂ ChartPolynomials R x).symm).trans
      (IsScalarTower.algebraMap_apply ℂ R T x).symm
  have hr : η r ≠ 0 := by
    change η (algebraMap ChartPolynomials R (exceptionalBoundaryAway a y)) ≠ 0
    rw [hη]
    intro hzero
    have hmem := (Ideal.algebraMap_residueField_eq_zero (I := chartPointIdeal y)).mp hzero
    exact exceptionalBoundaryAway_eval_ne_zero a y (RingHom.mem_ker.mp hmem)
  let c' := c.invertBoundaryFactor r
  let η' : T →+* (chartPointIdeal y).ResidueField :=
    IsLocalization.Away.lift (S := T) (g := η) r (isUnit_iff_ne_zero.mpr hr)
  have hG : c'.g = φ P := (c.invertBoundaryFactor_strict r).trans (congrArg L hg)
  have hE : algebraMap ChartPolynomials R (chartExceptionalEquation a) = r * c.t :=
    (chartExceptionalEquation_algebraMap_factor_through_point R a y).trans (congrArg (r * ·) ht.symm)
  have hT : c'.t = φ (chartExceptionalEquation a) :=
    (c.invertBoundaryFactor_boundary r).trans (congrArg L hE.symm)
  have hη' (x : R) : η' (L x) = η x :=
    IsLocalization.Away.lift_eq (R := R) (S := T) (g := η) r (isUnit_iff_ne_zero.mpr hr) x
  have hP (p : ChartPolynomials) : η' (φ p) = algebraMap ChartPolynomials (chartPointIdeal y).ResidueField p := by
    exact (hη' (algebraMap ChartPolynomials R p)).trans (hη p)
  have hUnits : (chartPointIdeal y).primeCompl ≤ (IsUnit.submonoid ℂ).comap (eval y) := by
    intro x hx
    exact isUnit_iff_ne_zero.mpr (fun he => hx (RingHom.mem_ker.mpr he))
  let α := Ideal.ResidueField.lift (chartPointIdeal y) (eval y) le_rfl hUnits
  refine ⟨T,inferInstance,inferInstance,n,φ,c',α.comp η',hφ,hℂ,hG,hT,?_⟩
  intro p
  change α (η' (φ p)) = eval y p
  rw [hP]
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ _

#print axioms etaleBoundaryCoordinates_fullBoundary

end
end MumfordUpstream.CubicAmbientTopology

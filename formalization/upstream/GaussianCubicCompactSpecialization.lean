import MumfordUpstream.CubicCompactAffineChart
import MumfordUpstream.GaussianAlgebraicCubicChart

/-! The fixed-parameter equations in the Gaussian change of
coordinates describe the corresponding affine open in the projective cubic. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open CubicCompactAffineChart CubicAlgebraicAmbient CubicAlgebraicEquations
open Mumford.Cubic Mumford.CubicDivisorTransition Mumford.CubicPlaneConfiguration
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option maxHeartbeats 425000

abbrev cubicCoefficientsAt (p : IncidenceIndex → ℂ) (param : ℂ) :=
  coefficients (branchPlaneRows p) param

private abbrev P := MvPolynomial (Fin 6) ℂ
private abbrev D := FibreChartPolynomial
private abbrev x (j : Fin 6) : P := MvPolynomial.X j

private abbrev y (j : Fin 5) (hj : j ≠ 0) : D := MvPolynomial.X ⟨j, hj⟩
private abbrev k : D := MvPolynomial.C (X : chartBase)
private abbrev c (a : ℂ) : D := MvPolynomial.C (C a)

private def specializeAmbient (param : ℂ) : P →ₐ[ℂ] D :=
  MvPolynomial.aeval ![k, y 1 (by decide), y 2 (by decide), y 3 (by decide), y 4 (by decide), c param]

private theorem specializeAmbient_coefficients (p : IncidenceIndex → ℂ) (param : ℂ) :
    (variableCoefficients p).map (specializeAmbient param) =
      (cubicCoefficientsAt p param).map c := by
  simp [specializeAmbient, variableCoefficients, CubicCoefficients.map, LinearCoefficients.map,
    cubicCoefficientsAt, coefficients, c, IsScalarTower.algebraMap_apply ℂ chartBase D,
    MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]

private theorem dehomogeneousInfinity (p : IncidenceIndex → ℂ) (param : ℂ) :
    compactAffineEquation (cubicCoefficientsAt p param) =
      infinityEquation ((cubicCoefficientsAt p param).map c) k 1
        (y 1 (by decide)) (y 2 (by decide)) (y 3 (by decide)) (y 4 (by decide)) := by
  let A := cubicCoefficientsAt p param
  let g := dehomogenizeAux chartBase (0 : Fin 5)
  let i : ℂ →+* MvPolynomial (Fin 5) chartBase := MvPolynomial.C.comp Polynomial.C
  change g (infinityEquation (A.map i) (MvPolynomial.C X) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) = _
  have hA : (A.map i).map g = A.map c := by
    simp [CubicCoefficients.map, LinearCoefficients.map, i, g, c]
  rw [map_infinityEquation, hA]
  simp only [g, dehomogenizeAux_C, dehomogenizeAux_X_self,
    dehomogenizeAux_X_ne chartBase 0 (by decide : (1 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (2 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (3 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (4 : Fin 5) ≠ 0)]
  rfl

private theorem specializeAmbient_equation (p : IncidenceIndex → ℂ) (param : ℂ) :
    specializeAmbient param (algebraicCubicChartEquation p) = compactAffineEquation (cubicCoefficientsAt p param) := by
  change (specializeAmbient param).toRingHom (infinityEquation (variableCoefficients p) (x 0) 1
      (x 1) (x 2) (x 3) (x 4)) = _
  refine (map_infinityEquation (specializeAmbient param).toRingHom _ _ _ _ _ _ _).trans ?_
  change infinityEquation ((variableCoefficients p).map (specializeAmbient param))
    (specializeAmbient param (x 0)) (specializeAmbient param 1)
    (specializeAmbient param (x 1)) (specializeAmbient param (x 2))
    (specializeAmbient param (x 3)) (specializeAmbient param (x 4)) = _
  rw [specializeAmbient_coefficients, map_one]
  simp only [specializeAmbient, MvPolynomial.aeval_X]
  exact (dehomogeneousInfinity p param).symm

/-- On the compact cubic the variable cubic coefficient specializes to
the chosen fixed parameter. -/
def cubicChartSpecialization (p : IncidenceIndex → ℂ) (param : ℂ) :
    AlgebraicCubicChartRing p →ₐ[ℂ] CompactAffineRing (cubicCoefficientsAt p param) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (specializeAmbient param)) (by
    change Ideal.span {algebraicCubicChartEquation p} ≤
      RingHom.ker ((Ideal.Quotient.mkₐ ℂ (Ideal.span {compactAffineEquation (cubicCoefficientsAt p param)})).comp
        (specializeAmbient param)).toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    change Ideal.Quotient.mk _ (specializeAmbient param (algebraicCubicChartEquation p)) = 0
    rw [specializeAmbient_equation]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

theorem cubicChartSpecialization_second (p : IncidenceIndex → ℂ) (param : ℂ) :
    cubicChartSpecialization p param (Ideal.Quotient.mk _ (x 1)) =
      Ideal.Quotient.mk _ (y 1 (by decide)) := by
  change Ideal.Quotient.mk _ (specializeAmbient param (x 1)) = _
  simp [specializeAmbient]

theorem cubicChartSpecialization_coordinate (p : IncidenceIndex → ℂ) (param : ℂ) (i : Fin 5) :
    cubicChartSpecialization p param (Ideal.Quotient.mk _ (x i.castSucc)) =
      Ideal.Quotient.mk _ (if hi : i = 0 then k else y i hi) := by
  change Ideal.Quotient.mk _ (specializeAmbient param (x i.castSucc)) = _
  simp only [specializeAmbient, x, MvPolynomial.aeval_X]
  fin_cases i <;> rfl

theorem cubicChartSpecialization_parameter (p : IncidenceIndex → ℂ) (param : ℂ) :
    cubicChartSpecialization p param (Ideal.Quotient.mk _ (x 5)) = algebraMap ℂ _ param := by
  change Ideal.Quotient.mk _ (specializeAmbient param (x 5)) = algebraMap ℂ _ param
  rw [specializeAmbient, MvPolynomial.aeval_X]
  rfl

private def liftAmbient {S : Type} [CommRing S] (g : P →+* S) : D →+* S :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (g.comp MvPolynomial.C) (g (x 0)))
    (fun j => g (x (Fin.castLE (by decide) j.val)))

private theorem liftAmbient_comp {S : Type} [CommRing S] (param : ℂ) (g : P →+* S)
    (h : g (x 5) = g (MvPolynomial.C param)) :
    (liftAmbient g).comp (specializeAmbient param).toRingHom = g := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [specializeAmbient, liftAmbient, IsScalarTower.algebraMap_apply ℂ chartBase D,
      MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  · intro j
    fin_cases j <;>
      simp [specializeAmbient, liftAmbient, c, k, y, x, ← h]

private theorem specializeAmbient_surjective (param : ℂ) :
    Function.Surjective (specializeAmbient param) := by
  have h : (specializeAmbient param).toRingHom.comp (liftAmbient (RingHom.id P)) = RingHom.id D := by
    apply MvPolynomial.ringHom_ext
    · have ht : ((specializeAmbient param).toRingHom.comp
          (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* P) (x 0))) = MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro a
          simp [specializeAmbient, c, IsScalarTower.algebraMap_apply ℂ chartBase D,
            MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
        · simp [specializeAmbient, k]
      intro a
      simpa [liftAmbient] using RingHom.congr_fun ht a
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp_all [specializeAmbient, liftAmbient, y, x]
      exact (hj rfl).elim
  intro a
  exact ⟨liftAmbient (RingHom.id P) a, RingHom.congr_fun h a⟩

theorem cubicChartSpecialization_surjective (p : IncidenceIndex → ℂ) (param : ℂ) :
    Function.Surjective (cubicChartSpecialization p param) := by
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨z, rfl⟩ := specializeAmbient_surjective param b
  exact ⟨Ideal.Quotient.mk _ z, rfl⟩

def cubicChartSpecializationMap (p : IncidenceIndex → ℂ) (param : ℂ) :
    Spec (.of (CompactAffineRing (cubicCoefficientsAt p param))) ⟶
      (affineSchemeOver ℂ (AlgebraicCubicChartRing p)).left :=
  Spec.map (CommRingCat.ofHom (cubicChartSpecialization p param).toRingHom)

private abbrev S (p : IncidenceIndex → ℂ) := AlgebraicCubicChartRing p
private abbrev S' (p : IncidenceIndex → ℂ) (param : ℂ) := CompactAffineRing (cubicCoefficientsAt p param)

private def toParameter (p : IncidenceIndex → ℂ) : ℂ[X] →ₐ[ℂ] S p :=
  Polynomial.aeval (Ideal.Quotient.mk _ (x 5) : S p)

private abbrev F (p : IncidenceIndex → ℂ) : CommRingCat.of ℂ[X] ⟶ CommRingCat.of (S p) :=
  CommRingCat.ofHom (toParameter p).toRingHom

private abbrev E (param : ℂ) : CommRingCat.of ℂ[X] ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom (Polynomial.evalRingHom param)

private abbrev J (p : IncidenceIndex → ℂ) (param : ℂ) :
    CommRingCat.of (S p) ⟶ CommRingCat.of (S' p param) :=
  CommRingCat.ofHom (cubicChartSpecialization p param).toRingHom

private abbrev K (p : IncidenceIndex → ℂ) (param : ℂ) :
    CommRingCat.of ℂ ⟶ CommRingCat.of (S' p param) :=
  CommRingCat.ofHom (algebraMap ℂ (S' p param))

private theorem fixedRingSquare (p : IncidenceIndex → ℂ) (param : ℂ) :
    F p ≫ J p param = E param ≫ K p param := by
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change cubicChartSpecialization p param ((toParameter p) (C a)) = algebraMap ℂ (S' p param) (eval param (C a))
    rw [toParameter, Polynomial.aeval_C, Polynomial.eval_C, AlgHom.commutes]
  · change cubicChartSpecialization p param ((toParameter p) X) = algebraMap ℂ (S' p param) (eval param X)
    rw [toParameter, Polynomial.aeval_X, eval_X]
    exact cubicChartSpecialization_parameter p param

private abbrev rawCocone {p : IncidenceIndex → ℂ} {param : ℂ} (s : PushoutCocone (F p) (E param)) :
    P →+* s.pt :=
  s.inl.hom.comp (Ideal.Quotient.mk _)

private theorem rawCocone_parameter {p : IncidenceIndex → ℂ} {param : ℂ}
    (s : PushoutCocone (F p) (E param)) : rawCocone s (x 5) = rawCocone s (MvPolynomial.C param) := by
  have hX := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) X
  have hC := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (C param)
  change s.inl.hom ((toParameter p) X) = s.inr.hom (eval param X) at hX
  change s.inl.hom ((toParameter p) (C param)) = s.inr.hom (eval param (C param)) at hC
  rw [toParameter, Polynomial.aeval_X, eval_X] at hX
  rw [toParameter, Polynomial.aeval_C, eval_C] at hC
  exact hX.trans hC.symm

private def fixedRingDesc {p : IncidenceIndex → ℂ} {param : ℂ} (s : PushoutCocone (F p) (E param)) :
    CommRingCat.of (S' p param) ⟶ s.pt :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (liftAmbient (rawCocone s)) (by
    change Ideal.span {compactAffineEquation (cubicCoefficientsAt p param)} ≤ RingHom.ker (liftAmbient (rawCocone s))
    rw [Ideal.span_singleton_le_iff_mem]
    have h := RingHom.congr_fun (liftAmbient_comp param (rawCocone s) (rawCocone_parameter s))
      (algebraicCubicChartEquation p)
    change liftAmbient (rawCocone s) (specializeAmbient param (algebraicCubicChartEquation p)) =
      s.inl.hom (Ideal.Quotient.mk _ (algebraicCubicChartEquation p)) at h
    rw [specializeAmbient_equation] at h
    have hz : Ideal.Quotient.mk (Ideal.span {algebraicCubicChartEquation p}) (algebraicCubicChartEquation p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact h.trans ((congrArg s.inl.hom hz).trans (map_zero _))))

private theorem fixedRingDesc_left {p : IncidenceIndex → ℂ} {param : ℂ}
    (s : PushoutCocone (F p) (E param)) : J p param ≫ fixedRingDesc s = s.inl := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun (liftAmbient_comp param (rawCocone s) (rawCocone_parameter s)) u

private theorem fixedRingDesc_right {p : IncidenceIndex → ℂ} {param : ℂ}
    (s : PushoutCocone (F p) (E param)) : K p param ≫ fixedRingDesc s = s.inr := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have h₀ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (fixedRingDesc_left s)) ((toParameter p) (C a))
  have h₁ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (C a)
  change (fixedRingDesc s).hom (cubicChartSpecialization p param ((toParameter p) (C a))) =
    s.inl.hom ((toParameter p) (C a)) at h₀
  change s.inl.hom ((toParameter p) (C a)) = s.inr.hom (eval param (C a)) at h₁
  rw [toParameter, Polynomial.aeval_C, AlgHom.commutes] at h₀
  rw [toParameter, Polynomial.aeval_C, eval_C] at h₁
  exact h₀.trans h₁

private theorem fixedRing_isPushout (p : IncidenceIndex → ℂ) (param : ℂ) :
    IsPushout (F p) (E param) (J p param) (K p param) := by
  refine ⟨⟨fixedRingSquare p param⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => fixedRingDesc s)
    (fun s => fixedRingDesc_left s) (fun s => fixedRingDesc_right s) ?_⟩⟩
  intro s m hm _
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨y, rfl⟩ := cubicChartSpecialization_surjective p param z
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm) y).trans
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (fixedRingDesc_left s)) y).symm

/-- The complex point of the cubic parameter line with the specified coordinate. -/
def cubicFixedParameterPoint (param : ℂ) : Spec (.of ℂ) ⟶ Spec (.of ℂ[X]) :=
  Spec.map (E param)

/-- The structure morphism of the affine chart of a fixed cubic. -/
def fixedCubicAffineStructure (p : IncidenceIndex → ℂ) (param : ℂ) :
    Spec (.of (CompactAffineRing (cubicCoefficientsAt p param))) ⟶ Spec (.of ℂ) :=
  Spec.map (K p param)

/-- The affine open in the glued compact cubic is the actual fiber of
the variable cubic chart over its specified coefficient. -/
theorem cubicChartSpecialization_isPullback (p : IncidenceIndex → ℂ) (param : ℂ) :
    IsPullback (cubicChartSpecializationMap p param) (fixedCubicAffineStructure p param)
      (algebraicCubicChartParameter p).left (cubicFixedParameterPoint param) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (fixedRing_isPushout p param)

#print axioms cubicChartSpecialization
#print axioms cubicChartSpecialization_parameter
#print axioms cubicChartSpecialization_surjective
#print axioms cubicChartSpecialization_isPullback

end

end MumfordUpstream.GaussianCompactCubicChart

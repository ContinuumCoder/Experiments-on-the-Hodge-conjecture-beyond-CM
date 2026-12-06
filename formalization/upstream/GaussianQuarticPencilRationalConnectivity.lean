import MumfordUpstream.GaussianQuarticConicSpecialization
import MumfordUpstream.GaussianQuarticPlaneConicGeometry
import MumfordUpstream.MarkedConicProjectiveModel
import MumfordUpstream.IntegralAffineProjectiveModel

/-! Two successive affine pencils give the projective rational
connectedness needed for the actual Gaussian quartic fibres. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover Mumford.PolynomialParameter
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

private theorem scaledDiscriminant_map {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (q : R[X]) (a : K) :
    quadraticCoefficientDiscriminant (Polynomial.C a * q.map f) =
      a^2 * f (quadraticCoefficientDiscriminant q) := by
  simp only [quadraticCoefficientDiscriminant, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    map_sub, map_mul, map_pow, map_ofNat]
  ring

private theorem affine_locallyOfFiniteType (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : LocallyOfFiniteType (affineSchemeOver ℂ A).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ A))

private theorem isIntegral_of_affineIso {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    {Y : Over (Spec (.of ℂ))} (e : affineSchemeOver ℂ A ≅ Y) : IsIntegral Y.left := by
  let _ : IsIntegral (Spec (.of A)) := inferInstance
  let _ : IsIntegral ((Over.forget _).obj (affineSchemeOver ℂ A)) :=
    inferInstanceAs (IsIntegral (Spec (.of A)))
  let E := (Over.forget _).mapIso e
  let _ : Nonempty Y.left := ⟨E.hom (genericPoint (Spec (.of A)))⟩
  exact isIntegral_of_isOpenImmersion E.inv

/-- The general actual slope fibre is an open of a smooth rational
curve. -/
theorem gaussianQuarticSlopeCofinite_rationalModels
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s t : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) (ht : t ≠ 0) (y : ℂ)
    (hy : eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0)
    (hDisc : quadraticCoefficientDiscriminant (gaussianQuarticConicPolynomial p c s t y) ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ u ∉ bad,
      IsIntegral (actualComplexFibre (gaussianQuarticSlopeProjection p hp c s t y) (finiteParameterPoint u)).left ∧
      ∃ X : Variety, RationallyConnected X ∧
        CommonNonemptyOpen X.toOver
          (actualComplexFibre (gaussianQuarticSlopeProjection p hp c s t y) (finiteParameterPoint u)) := by
  obtain ⟨bad,hBad,h⟩ := gaussianQuarticSlopeDenominator_cofinite_nonzero p hp hs hs₁ ht y
  let Q := gaussianQuarticConicPolynomial p c s t y
  let D := quadraticCoefficientDiscriminant Q
  refine ⟨bad ∪ D.rootSet ℂ, hBad.union (Polynomial.rootSet_finite (p := D) ℂ), fun u hu => ?_⟩
  let q := gaussianQuarticSlopeRadicand p c s t y u
  let d := gaussianQuarticSlopeDenominator p s t y u
  have hdeg : q.natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_map_le.trans (gaussianQuarticConicPolynomial_degree_le_two p hp c s t y))
  have hD : D.eval u ≠ 0 := fun hz => hu (Or.inr (Polynomial.mem_rootSet.mpr ⟨hDisc,hz⟩))
  have hΔ : quadraticCoefficientDiscriminant q ≠ 0 := by
    change quadraticCoefficientDiscriminant (Polynomial.C (c*s*(s-1)) * Q.map _) ≠ 0
    rw [scaledDiscriminant_map]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc hs) (sub_ne_zero.mpr hs₁))) hD
  have hd : d ≠ 0 := fun hzero => (h u (fun hmem => hu (Or.inl hmem))) (by
    change d.eval 1 = 0
    rw [hzero, Polynomial.eval_zero])
  obtain ⟨hS,hOpen⟩ := markedConicProjectiveModel q d hdeg hΔ hd
  let _ : IsDomain (LocalizedRootAlgebra q d) := hS
  let e := gaussianQuarticSlopeFibreIso p hp c s t y u hy
  exact ⟨isIntegral_of_affineIso e, parameterLineVariety, parameterLineVariety_rationallyConnected,
    commonNonemptyOpen_compIso e hOpen⟩

/-- The general actual plane fibre has an integral smooth projective
rationally connected model. -/
theorem gaussianQuarticPlaneCofinite_rationalModels (ghs : RationalConnectivityFromAffineGeneralFibres)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t ∉ bad,
      IsIntegral (actualComplexFibre (gaussianQuarticLineProjection p hp c s) (finiteParameterPoint t)).left ∧
      ∃ X : Variety, RationallyConnected X ∧
        CommonNonemptyOpen X.toOver
          (actualComplexFibre (gaussianQuarticLineProjection p hp c s) (finiteParameterPoint t)) := by
  obtain ⟨bad₀,h₀,hTrans⟩ := gaussianQuarticPlaneResidual_cofinite_transverse_branchLine p hp hc hs hs₁
  obtain ⟨bad₁,h₁,hDisc⟩ := gaussianQuarticConic_cofinite_nonzeroDiscriminant p hp hc hs hs₁
  refine ⟨(bad₀ ∪ bad₁).insert 0, (h₀.union h₁).insert 0, fun t ht => ?_⟩
  have ht₀ : t ∉ bad₀ := fun h => ht (Set.mem_insert_of_mem _ (Or.inl h))
  have ht₁ : t ∉ bad₁ := fun h => ht (Set.mem_insert_of_mem _ (Or.inr h))
  have ht₂ : t ≠ 0 := fun h => ht (Set.mem_insert_iff.mpr (Or.inl h))
  obtain ⟨y₀,_,hDeriv⟩ := hTrans t ht₀
  obtain ⟨y,hy,hy'⟩ := hDisc t ht₁
  let A := GaussianQuarticMarkedPlane p hp c s t
  let U := affineSchemeOver ℂ A
  let hA : IsDomain A := gaussianQuarticMarkedPlane_isDomain p hp hc hs hs₁ ht₂
    (fun h => hDeriv (by simp [h]))
  let _ : IsDomain A := hA
  let _ : Algebra.FiniteType ℂ A := finiteType_localizedRootAlgebra _ _
  let _ : IsIntegral U.left := inferInstanceAs (IsIntegral (Spec (.of A)))
  let f := gaussianQuarticSlopeProjection p hp c s t y
  obtain ⟨X,hX⟩ := exists_projectiveModel_of_integralAffine A
  have hRC : RationallyConnected X := ghs f (gaussianQuarticSlopeProjection_isDominant p hp c hs hs₁ ht₂ y)
    inferInstance (inferInstanceAs (IsAffine (Spec (.of A)))) (affine_locallyOfFiniteType A)
    (gaussianQuarticSlopeCofinite_rationalModels p hp hc hs hs₁ ht₂ y hy hy') X hX
  let e := gaussianQuarticPlaneFibreIso p hp c s t
  exact ⟨isIntegral_of_affineIso e, X,hRC,commonNonemptyOpen_compIso e hX⟩

/-- The quartic model required by the Gaussian argument follows from
Graber–Harris–Starr applied to the two explicit pencils. -/
theorem gaussianFixedQuarticCofinite_rationalModels_of_pencils
    (ghs : RationalConnectivityFromAffineGeneralFibres)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad,
      IsIntegral (actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)).left ∧
      ∃ X : Variety, RationallyConnected X ∧
        CommonNonemptyOpen X.toOver (actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)) := by
  refine ⟨{0,1}, (Set.finite_singleton (1 : ℂ)).insert 0, fun s hs => ?_⟩
  have hs₀ : s ≠ 0 := fun h => hs (Set.mem_insert_iff.mpr (Or.inl h))
  have hs₁ : s ≠ 1 := fun h => hs (Set.mem_insert_iff.mpr (Or.inr h))
  let A := FixedQuarticMarkedChart p hp c s
  let U := affineSchemeOver ℂ A
  let _ : IsDomain A := quarticMonicChart_localizedRootAlgebra_isDomain p hp
    (mul_ne_zero (mul_ne_zero hc hs₀) (sub_ne_zero.mpr hs₁))
    (mul_ne_zero (pow_ne_zero 2 hc) hs₀) (s-1) _ (gaussianFixedQuarticDenominator_ne_zero p s hs₀ hs₁)
  let _ : Algebra.FiniteType ℂ A := finiteType_localizedRootAlgebra _ _
  let _ : IsIntegral U.left := inferInstanceAs (IsIntegral (Spec (.of A)))
  obtain ⟨X,hX⟩ := exists_projectiveModel_of_integralAffine A
  have hR : RationallyConnected X := ghs (gaussianQuarticLineProjection p hp c s)
    (gaussianQuarticLineProjection_isDominant p hp c hs₀ hs₁)
    inferInstance (inferInstanceAs (IsAffine (Spec (.of A)))) (affine_locallyOfFiniteType A)
    (gaussianQuarticPlaneCofinite_rationalModels ghs p hp hc hs₀ hs₁) X hX
  let e := (affineIsoOfAlgEquiv (gaussianFixedQuarticFibreEquiv p hp c s).symm).trans
    (gaussianFixedQuarticFibreSpecIso p c s)
  exact ⟨gaussianFixedQuarticFibre_isIntegral p hp hc hs₀ hs₁, X,hR,commonNonemptyOpen_compIso e hX⟩

/-- A smooth projective model of the marked Gaussian fibre is
rationally connected at every nonzero parameter. -/
theorem gaussianFixedModel_rationallyConnected_of_pencils
    (ghs : RationalConnectivityFromAffineGeneralFibres)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0)
    (hFT : LocallyOfFiniteType (affineSchemeOver ℂ (GaussianFixedNormalizedRing p c)).hom)
    (W : Variety) (hOpen : CommonNonemptyOpen W.toOver (affineSchemeOver ℂ (GaussianFixedNormalizedRing p c))) :
    RationallyConnected W := by
  let R := GaussianFixedNormalizedRing p c
  let _ : IsDomain R := gaussianFixedNormalizedRing_isDomain p c hc
  exact ghs (gaussianFixedEllipticParameter p c) (gaussianFixedEllipticParameter_isDominant p c hc)
    (inferInstanceAs (IsIntegral (Spec (.of R)))) (inferInstanceAs (IsAffine (Spec (.of R))))
    hFT (gaussianFixedQuarticCofinite_rationalModels_of_pencils ghs p hp c hc) W hOpen

#print axioms gaussianQuarticSlopeCofinite_rationalModels
#print axioms gaussianQuarticPlaneCofinite_rationalModels
#print axioms gaussianFixedModel_rationallyConnected_of_pencils

end
end MumfordUpstream.GaussianWeierstrassScheme

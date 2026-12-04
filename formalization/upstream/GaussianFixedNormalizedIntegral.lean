import MumfordUpstream.GaussianWeierstrassFixedNormalizedRing
import Mumford.GaussianFixedParameterEisenstein
import Mumford.IrreducibleOpenComponent

/-! The marked original fibre at a nonzero parameter has an integral
quartic model. The original elliptic coordinate is the Eisenstein prime. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover MvPolynomial
open AlgebraicGeometry CategoryTheory Limits Set
open MumfordUpstream.GaussianCompactCubicChart MumfordUpstream.GaussianAuxiliaryCurves
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev B := MvPolynomial (Fin 4) ℂ
private abbrev A := MvPolynomial (Fin 3) ℂ
abbrev gaussianEllipticParameterSeparation : B ≃ₐ[ℂ] A[X] :=
  (renameEquiv ℂ (finSuccEquivLast : Fin 4 ≃ Option (Fin 3))).trans (optionEquivLeft ℂ (Fin 3))

private abbrev e := gaussianEllipticParameterSeparation

private theorem sep_castSucc (i : Fin 3) : e (X i.castSucc) = Polynomial.C (X i) := by
  simp [e,finSuccEquivLast_castSucc]

theorem gaussianEllipticParameterSeparation_apply : e (X 3) = Polynomial.X := by
  have h : finSuccEquivLast (3 : Fin 4) = none := finSuccEquivLast_last
  simp [e,h,optionEquivLeft_X_none]

private theorem sep_const (c : ℂ) : e (algebraMap ℂ B c) = Polynomial.C (C c) :=
  AlgEquiv.commutes e c

private theorem sep_incidence (z : ℂ) :
    e (fixedIncidenceValue (X : Fin 4 → B) z) = Polynomial.C (monicIncidencePolynomial z) := by
  have h₀ : e (X 0) = Polynomial.C (X 0) := sep_castSucc 0
  have h₁ : e (X 1) = Polynomial.C (X 1) := sep_castSucc 1
  have h₂ : e (X 2) = Polynomial.C (X 2) := sep_castSucc 2
  simp only [fixedIncidenceValue,monicIncidencePolynomial,map_pow,map_mul,map_add,map_sub,
    sep_const,h₀,h₁,h₂]

private theorem sep_block (p : IncidenceIndex → ℂ) (b : Fin 4 → IncidenceIndex) :
    e (fixedIncidenceBlock p (X : Fin 4 → B) b) = Polynomial.C (monicIncidenceProduct p b) := by
  simp only [fixedIncidenceBlock,monicIncidenceProduct,map_prod,sep_incidence]

theorem gaussianFixedNormalizedRadicand_separation (p : IncidenceIndex → ℂ) (c : ℂ) :
    e (gaussianFixedNormalizedRadicand p c) = Polynomial.X * gaussianFixedEllipticFactor p c := by
  simp only [gaussianFixedNormalizedRadicand,gaussianUntwistedRadicand,map_mul,map_sub,map_one,
    map_add,map_pow,sep_const,gaussianEllipticParameterSeparation_apply,sep_block]
  unfold gaussianFixedEllipticFactor
  ring

theorem gaussianFixedNormalizedDenominator_separation (p : IncidenceIndex → ℂ) :
    e (gaussianFixedNormalizedDenominator p) =
      Polynomial.C (monicIncidenceProduct p Sum.inl * monicIncidenceProduct p Sum.inr) *
          (Polynomial.X * (Polynomial.X - 1)) := by
  simp only [gaussianFixedNormalizedDenominator,map_mul,map_sub,map_one,sep_block,
    gaussianEllipticParameterSeparation_apply]

private theorem rootDomainOfIrreducible {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R[X]] (a : R) (h : Irreducible (rootEquation a)) :
    IsDomain (RootAlgebra a) :=
  AdjoinRoot.isDomain_of_prime (f := rootEquation a) h.prime

/-- The exact normalized Gaussian fibre over each nonzero parameter is
an integral affine quadratic extension before removing branch points. -/
theorem gaussianFixedQuadraticAlgebra_isDomain (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    IsDomain (GaussianFixedQuadraticAlgebra p c) := by
  let f := rootEquation (gaussianFixedNormalizedRadicand p c)
  have he : f.map e.toRingHom = Polynomial.X^2 - Polynomial.C (Polynomial.X *
      gaussianFixedEllipticFactor p c) := by
    change (Polynomial.X ^ 2 - Polynomial.C (gaussianFixedNormalizedRadicand p c)).map e.toRingHom = _
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change Polynomial.X ^ 2 - Polynomial.C (e (gaussianFixedNormalizedRadicand p c)) = _
    rw [gaussianFixedNormalizedRadicand_separation]
  have hIrr : Irreducible f := by
    apply (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv e)).mp
    change Irreducible (f.map e.toRingHom)
    rw [he]
    exact gaussianFixedEllipticDoubleCover_irreducible p hc
  exact rootDomainOfIrreducible (gaussianFixedNormalizedRadicand p c) hIrr

private theorem gaussianFixedNormalizedDenominator_ne_zero (p : IncidenceIndex → ℂ) :
    gaussianFixedNormalizedDenominator p ≠ 0 := by
  have hb (g : Fin 4 → IncidenceIndex) : Polynomial.C (monicIncidenceProduct p g) ≠ 0 := by
    intro hz
    apply Finset.prod_ne_zero_iff.mpr (fun i _ => monicIncidencePolynomial_ne_zero (p (g i)))
    exact Polynomial.C_injective (hz.trans Polynomial.C_0.symm)
  have hx : (Polynomial.X : A[X]) - 1 ≠ 0 := by simpa using (Polynomial.X_sub_C_ne_zero (1 : A))
  intro h
  have h' := congrArg e h
  simp only [gaussianFixedNormalizedDenominator,map_mul,map_sub,map_zero,map_one,
    sep_block,gaussianEllipticParameterSeparation_apply] at h'
  exact (mul_ne_zero (mul_ne_zero (hb _) (hb _)) (mul_ne_zero Polynomial.X_ne_zero hx)) h'

theorem gaussianFixedNormalizedRing_isDomain (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    IsDomain (GaussianFixedNormalizedRing p c) := by
  let R := GaussianFixedQuadraticAlgebra p c
  let f := rootEquation (gaussianFixedNormalizedRadicand p c)
  let d := gaussianFixedNormalizedDenominator p
  let δ := algebraMap B R d
  let : IsDomain R := gaussianFixedQuadraticAlgebra_isDomain p c hc
  have hδ : δ ≠ 0 := by
    change AdjoinRoot.of f d ≠ 0
    have hdeg : f.degree ≠ 0 := by
      simp [f,rootEquation,Polynomial.degree_X_pow_sub_C]
    intro hz
    exact gaussianFixedNormalizedDenominator_ne_zero p
      ((AdjoinRoot.of.injective_of_degree_ne_zero hdeg) (hz.trans (map_zero _).symm))
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers δ)
    (S := GaussianFixedNormalizedRing p c)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hδ))

theorem gaussianFixedNormalizedBase_injective (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    Function.Injective (algebraMap B (GaussianFixedNormalizedRing p c)) := by
  let R := GaussianFixedQuadraticAlgebra p c
  let N := GaussianFixedNormalizedRing p c
  let f := rootEquation (gaussianFixedNormalizedRadicand p c)
  let d := gaussianFixedNormalizedDenominator p
  let δ := algebraMap B R d
  let : IsDomain R := gaussianFixedQuadraticAlgebra_isDomain p c hc
  have hd : f.degree ≠ 0 := by simp [f,rootEquation,Polynomial.degree_X_pow_sub_C]
  have hA : Function.Injective (algebraMap B R) := AdjoinRoot.of.injective_of_degree_ne_zero hd
  have hδ : δ ≠ 0 := by
    intro hz
    exact gaussianFixedNormalizedDenominator_ne_zero p (hA (hz.trans (map_zero _).symm))
  have hN : Function.Injective (algebraMap R N) := IsLocalization.injective N
    (M := Submonoid.powers δ) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hδ))
  intro x y h
  apply hA
  apply hN
  simpa only [← IsScalarTower.algebraMap_apply] using h

/-- The branch-free open in the original Gaussian fibre is integral at
every nonzero finite value of the manuscript parameter. -/
theorem gaussianOriginalMarkedFibre_isIntegral (p : IncidenceIndex → ℂ) (r : RootParameterCharacter)
    (hc : rootOriginalCharacter r puncturedParameterCoordinate ≠ 0) :
    IsIntegral (originalGaussianFibre p r) := by
  let c := rootOriginalCharacter r puncturedParameterCoordinate
  let N := GaussianFixedNormalizedRing p c
  let G := GaussianFixedWeierstrassRing p c
  let f : G ≃ₐ[ℂ] N := gaussianFixedNormalizedEquiv p c hc
  let : IsDomain N := gaussianFixedNormalizedRing_isDomain p c hc
  let : IsDomain G := Function.Injective.isDomain f.toRingHom f.injective
  let e := gaussianFixedWeierstrassFibreIso p r
  let : Nonempty (originalGaussianFibre p r) := ⟨e.hom (genericPoint (Spec (.of G)))⟩
  exact isIntegral_of_isOpenImmersion e.inv

/-- At a deleted nonzero value, any irreducible component other than
the closure of the actual marked open misses that open. -/
theorem gaussianMarkedFibre_unique_component (p : IncidenceIndex → ℂ) (r : RootParameterCharacter)
    (hc : rootOriginalCharacter r puncturedParameterCoordinate ≠ 0)
    {W : Over (Spec (.of ℂ))}
    (f : W ⟶ MumfordUpstream.CyclicPeriodCompactCurve.compactPeriodParameterLine)
    (v : OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints.affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ W)
    (hv : IsOpenImmersion v.left) (h : v ≫ f = gaussianWeierstrassParameter p) :
    let j := gaussianOriginalFibreLift p r f v h
    ∃! C, C ∈ irreducibleComponents (↥(pullback f.left (gaussianOriginalParameterPoint r) : Scheme)) ∧
      (C ∩ range j).Nonempty := by
  intro j
  let : IsIntegral (originalGaussianFibre p r) := gaussianOriginalMarkedFibre_isIntegral p r hc
  letI : IsOpenImmersion j := gaussianOriginalFibreLift_isOpenImmersion p r f v hv h
  have hIrred := (IrreducibleSpace.isIrreducible_univ (originalGaussianFibre p r)).image j j.continuous.continuousOn
  rw [Set.image_univ] at hIrred
  exact Mumford.exists_unique_component_meeting_irreducible_open j.isOpenEmbedding.isOpen_range hIrred

#print axioms gaussianFixedQuadraticAlgebra_isDomain
#print axioms gaussianFixedNormalizedRing_isDomain
#print axioms gaussianOriginalMarkedFibre_isIntegral
#print axioms gaussianMarkedFibre_unique_component

end
end MumfordUpstream.GaussianWeierstrassScheme

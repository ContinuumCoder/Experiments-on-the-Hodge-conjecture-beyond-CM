import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.PID
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts

/-! Smoothness and the coheight bound on the literal complex parameter line. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] specializationOrder

private abbrev P := ProjectiveLine.projectiveLine ℂ
private abbrev sP := ProjectiveLine.structureMap ℂ

set_option backward.isDefEq.respectTransparency true in
private theorem polynomialPrime_height_le_one (k : Type) [Field k]
    (y : PrimeSpectrum (Polynomial k)) : y.asIdeal.height ≤ (1 : ℕ∞) := by
  let pid : IsPrincipalIdealRing (Polynomial k) :=
    @EuclideanDomain.instIsPrincipalIdealRing (Polynomial k) Polynomial.instEuclideanDomain
  have hdim : Ring.KrullDimLE 1 (Polynomial k) :=
    @IsPrincipalIdealRing.krullDimLE_one (Polynomial k) _ pid
  have hd : ringKrullDim (Polynomial k) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (Ring.krullDimLE_iff (R := Polynomial k) (n := 1)).mp hdim
  rw [Nat.cast_one] at hd
  have h : (y.asIdeal.height : WithBot ℕ∞) ≤ 1 :=
    (Ideal.height_le_ringKrullDim_of_ne_top y.isPrime.ne_top).trans hd
  exact WithBot.coe_le_coe.mp h

private theorem polynomialSpec_coheight_le_one (y : Spec (.of (Polynomial ℂ))) :
    Order.coheight y ≤ 1 :=
  le_of_eq_of_le (idealHeight_eq_coheight (.of (Polynomial ℂ)) y).symm
    (polynomialPrime_height_le_one ℂ y)

theorem complexProjectiveLine_coheight_le_one (x : P) : Order.coheight x ≤ 1 := by
  have hm : x ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i,y,hy⟩ := Opens.mem_iSup.mp hm
  subst x
  exact le_of_eq_of_le (coheight_eq_of_isOpenImmersion (x := y) (ProjectiveLine.chartMap ℂ i))
    (polynomialSpec_coheight_le_one y)

/-- Both polynomial charts are smooth over the ground field. -/
theorem complexProjectiveLine_smooth : Smooth sP := by
  let C : P.OpenCover := Scheme.Cover.mkOfCovers _
    (fun _ : Bool => Spec (.of (Polynomial ℂ))) (ProjectiveLine.chartMap ℂ)
    (by
      intro x
      have hm : x ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
        rw [ProjectiveLine.chartMap_cover]
        trivial
      exact Opens.mem_iSup.mp hm)
    (ProjectiveLine.chartMap_isOpenImmersion ℂ)
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) C
  intro i
  change Smooth (ProjectiveLine.chartMap ℂ i ≫ ProjectiveLine.structureMap ℂ)
  rw [ProjectiveLine.chartMap_structureMap]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit))

#print axioms complexProjectiveLine_coheight_le_one
#print axioms complexProjectiveLine_smooth

end

end MumfordUpstream.FiniteCoverCompactification

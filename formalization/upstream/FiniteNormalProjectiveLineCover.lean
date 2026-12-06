import MumfordUpstream.ComplexProjectiveLineGeometry
import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters
import OAI.AlgebraicGeometry.HodgeConjecture.Products
import OAI.NumberTheory.PiExponent.Ampleness.AmpleFiniteProjectiveEmbedding
import OAI.NumberTheory.PiExponent.Ampleness.FinitePullbackAmple
import OAI.NumberTheory.PiExponent.Ampleness.ProjectiveO1Ample
import OAI.NumberTheory.PiExponent.Cohomology.AmpleCohomologyFinite
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts

/-! Smooth projective models for the finite normal covers of the complex line. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI OAI.AlgebraicGeometry OAI.PiExponent OAI.PiExponentSeshadri.Geometry
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

attribute [local instance] specializationOrder

private abbrev P := ProjectiveLine.projectiveLine ℂ
private abbrev sP := ProjectiveLine.structureMap ℂ

theorem finiteOverProjectiveLine_smoothDimensionOne {N : Scheme.{0}} [IsIntegral N]
    (f : N ⟶ P) [IsFinite f] [Surjective f]
    (hN : ∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x)) :
    SmoothOfRelativeDimension 1 (f ≫ sP) := by
  let : IsProper sP := ProjectiveLine.structureMap_isProper ℂ
  let t : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X}
  have ht : t.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let : Nontrivial (Spec (.of (Polynomial ℂ))) := ⟨⟨(⊥ : PrimeSpectrum (Polynomial ℂ)), ⟨t,ht⟩, by
    intro h
    have he := congrArg PrimeSpectrum.asIdeal h
    change (⊥ : Ideal (Polynomial ℂ)) = t at he
    have hmem : (Polynomial.X : Polynomial ℂ) ∈ t := Ideal.subset_span (Set.mem_singleton _)
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (he.symm ▸ hmem))⟩⟩
  let : Nontrivial P := (ProjectiveLine.chartMap ℂ false).isOpenEmbedding.injective.nontrivial
  let : Nontrivial N := f.surjective.nontrivial
  exact NumericalDimensionOne.smooth_dimension_one_of_normal_curve (f ≫ sP) hN
    (fun x => (NumericalDimensionOne.coheight_le_of_locallyQuasiFinite f x).trans
      (complexProjectiveLine_coheight_le_one _))

theorem finiteOverProjectiveLine_projectivePresentation {N : Scheme.{0}} [IsIntegral N]
    (f : N ⟶ P) [IsFinite f] :
    Nonempty (SmoothProjective.ProjectivePresentation N (f ≫ sP)) := by
  let : IsProper sP := ProjectiveLine.structureMap_isProper ℂ
  let : IsProper (f ≫ sP) := inferInstance
  let : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace sP
  let : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace f
  let H : LineBundle N := (ProjectiveO1.lineBundle (R := ℂ) (σ := Bool)).pullback f
  have hH : H.IsAmple :=
    LineBundle.IsAmple.pullback_finite _ ProjectiveO1.lineBundle_ample f
  obtain ⟨n, j, hj, hbase⟩ := NumericalAmpleness.ample_finite_projective_embedding (f ≫ sP) H hH
  exact ⟨⟨n, j, hj, hbase⟩⟩

def finiteOverProjectiveLine_variety {N : Scheme.{0}} [IsIntegral N]
    (f : N ⟶ P) [IsFinite f] [Surjective f]
    (hN : ∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x)) :
    IntegralProjective.IntegralProjectiveVariety :=
  ⟨⟨N, f ≫ sP, Classical.choice (finiteOverProjectiveLine_projectivePresentation f),
    let : SmoothOfRelativeDimension 1 (f ≫ sP) :=
      finiteOverProjectiveLine_smoothDimensionOne f hN
    SmoothOfRelativeDimension.smooth 1 (f ≫ sP)⟩, inferInstance⟩

theorem finiteOverProjectiveLine_variety_dimension {N : Scheme.{0}} [IsIntegral N]
    (f : N ⟶ P) [IsFinite f] [Surjective f]
    (hN : ∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x)) :
    (finiteOverProjectiveLine_variety f hN).complexDimension = 1 := by
  let : SmoothOfRelativeDimension 1 (finiteOverProjectiveLine_variety f hN).structureMap :=
    finiteOverProjectiveLine_smoothDimensionOne f hN
  exact HodgeConjecture.Products.CM.SurfaceConstruction.complexDimension_eq_of_smooth _ 1

#print axioms finiteOverProjectiveLine_variety_dimension

end

end MumfordUpstream.FiniteCoverCompactification

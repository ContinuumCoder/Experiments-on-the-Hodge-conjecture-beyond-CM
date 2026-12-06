import MumfordUpstream.ConnectedOpenBetti
import MumfordUpstream.CompactInteriorOrthogonality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Compact support for cohomology complementary to degree one. -/

namespace MumfordUpstream.ConnectedOpenBetti

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveConstantExtension
open MumfordUpstream.CompactInteriorOrthogonality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n

/-- A first-Betti injection across an open inclusion yields a surjective
compact-support extension in the complementary degree on a compact manifold. -/
theorem interiorExtension_surjective_of_firstBettiInjection
    (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    (U : Opens M) (q : ℕ) (h : q + 1 = 2 * d)
    (hinj : Function.Injective
      (Functor.singularCohomologyPullback Q (Opens.inclusion' (X := TopCat.of M) U) 1).hom) :
    Function.Surjective (interiorExtension U q).hom := by
  let X := TopCat.of M
  let V := TopCat.of U
  let j := Opens.inclusion' (X := X) U
  let f := Functor.singularCohomologyPullback Q j 1
  let t := EvaluationNaturality.singularHomologyPushforward (R := ℚ) j 1
  let Xdual := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) X 1
  let Vdual := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) V 1
  have hEq (a : B X 1) : t.hom.dualMap (Xdual a) = Vdual (f a) := by
    ext η
    exact (EvaluationNaturality.singularEvaluation_naturality Q j 1 a η).symm
  have ht : Function.Surjective t.hom := LinearMap.dualMap_injective_iff.mp (by
    intro a b hab
    obtain ⟨x, rfl⟩ := Xdual.surjective a
    obtain ⟨y, rfl⟩ := Xdual.surjective b
    rw [hEq, hEq] at hab
    exact congrArg Xdual (hinj (Vdual.injective hab)))
  let D := Manifold.complexManifoldPoincareDuality d (M := U) q 1 h
  let O := CompactMeaning.complexManifoldOrdinaryCap d (M := M) q 1 h
  let P := ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) q 1 h
  let k := compactSupportedCohomologyForget Q X q
  let e := compactSupportedCohomologyIso Q X q
  have hO : e.inv ≫ P = O := CompactMeaning.ordinaryCap_eq_compactSupportCap d (M := M) q 1 h
  have hk : k ≫ O = P := by
    change e.hom ≫ O = P
    rw [← hO, e.hom_inv_id_assoc]
  have hIso : IsIso O := by
    let D' := Manifold.complexManifoldPoincareDuality d (M := M) q 1 h
    let _ : IsIso P := inferInstanceAs (IsIso D'.hom)
    rw [← hO]
    infer_instance
  intro a
  obtain ⟨η, hη⟩ := ht (O a)
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso D.hom).surjective η
  refine ⟨b, (ConcreteCategory.bijective_of_isIso O).injective ?_⟩
  change O (k (compactSupportOpenExtension (X := X) U q b)) = O a
  rw [← ConcreteCategory.comp_apply k O, hk]
  exact (CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply d U q 1 h b).trans hη

/-- If the open meets small neighborhoods in connected nonempty sets,
every class complementary to degree one has a compactly supported lift
inside the open. -/
theorem interiorExtension_surjective_of_connectedBasis
    (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    [LocallyPathConnectedSpace M] [StronglyLocallyContractibleSpace M] [MetrizableSpace M]
    (I : InjectiveResolution (constantRationalSheaf (TopCat.of M)))
    (U : Opens M) (q : ℕ) (h : q + 1 = 2 * d)
    (hconn : HasConnectedPreimageBasis (Opens.inclusion' (X := TopCat.of M) U)) :
    Function.Surjective (interiorExtension U q).hom :=
  interiorExtension_surjective_of_firstBettiInjection d U q h
    (firstBettiRestriction_injective_of_connectedBasis I U hconn)

#print axioms interiorExtension_surjective_of_connectedBasis

end

end MumfordUpstream.ConnectedOpenBetti

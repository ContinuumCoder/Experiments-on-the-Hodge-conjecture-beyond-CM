import MumfordUpstream.RelativeCycleEvaluation
import OAI.AlgebraicTopology.Duality.Poincare.Manifold
import OAI.AlgebraicTopology.Duality.Poincare.CanonicalCapNaturality

/-! Poincaré duality identifies the intersection of cycles carried by
disjoint opens with zero. This applies to nonadjacent intervals. -/

namespace MumfordUpstream

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev H (X : TopCat) (n : ℕ) := (Evaluation.singularScalarChains (R := ℚ) X).homology n

theorem poincareIntersection_eq_zero_of_disjoint_open
    (d : ℕ) (hDim : 1 + 1 = 2 * d)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M]
    (U V : Opens M) (hUV : Disjoint (U : Set M) (V : Set M))
    (u : H (TopCat.of U) 1) (v : H (TopCat.of V) 1) :
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1 hDim).inv
        (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) U) 1 u))
      (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := TopCat.of M) V) 1 v) = 0 := by
  let X := TopCat.of M
  let Q := ModuleCat.of ℚ ℚ
  let e := Manifold.complexManifoldPoincareDuality d (M := U) 1 1 hDim
  let E := Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1 hDim
  let c := e.inv u
  let b := CompactSupportExcision.compactSupportOpenExtension (X := X) U 1 c
  let a := CompactSupportCohomology.compactSupportedCohomologyForget Q X 1 b
  let iu := Opens.inclusion' (X := X) U
  let iv := Opens.inclusion' (X := X) V
  have hD : ComplexManifoldCap.complexManifoldCompactSupportCap d (M := U) 1 1 hDim c = u := by
    change e.hom (e.inv u) = u
    simpa only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hExt := (CanonicalCapNaturality.complexManifoldCompactSupportCap_open_apply d U 1 1 hDim c).trans
    (congrArg (singularHomologyPushforward (R := ℚ) iu 1) hD)
  have hEq : E.inv (singularHomologyPushforward (R := ℚ) iu 1 u) = a := by
    apply E.toLinearEquiv.injective
    change E.hom (E.inv _) = E.hom a
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    have h := ConcreteCategory.congr_hom (CompactMeaning.compactSupportCap_eq_ordinaryCap
      d (M := M) 1 1 hDim) b
    rw [CompactSupportCohomology.compactSupportedCohomologyIso_hom] at h
    exact hExt.symm.trans h.symm
  change Evaluation.singularEvaluation Q X 1 (E.inv (singularHomologyPushforward (R := ℚ) iu 1 u))
    (singularHomologyPushforward (R := ℚ) iv 1 v) = 0
  rw [hEq]
  obtain ⟨K,c₀,hK⟩ := CompactSupportColimit.compactSupportedCohomology_exists_stage Q
    (TopCat.of U) 1 c
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let A : Set X := (L : Set X)ᶜ
  have hA : (V : Set X) ⊆ A := by
    intro x hv hL
    have hLU : (L : Set X) ⊆ (U : Set X) :=
      CompactSupportExcision.openSupportImage_subset (X := X) U K
    exact Set.disjoint_left.mp hUV (hLU hL) hv
  let f : TopCat.of V ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.inclusion hA)
  have hF : f ≫ subspaceInclusion X A = iv := rfl
  let a₀ : relativeSingularCohomology Q X A 1 :=
    (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv c₀
  have hEncode : b = CompactSupportCohomology.compactSupportCohomologyι Q X L 1 a₀ := by
    have h := ConcreteCategory.congr_hom
      (CompactSupportExcision.compactSupportCohomologyι_openExtension (X := X) U K 1) c₀
    change CompactSupportExcision.compactSupportOpenExtension (X := X) U 1
      (CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 c₀) = _
      at h
    rw [hK] at h
    exact h
  have hForget : CompactSupportCohomology.compactSupportedCohomologyForget Q X 1
      (CompactSupportCohomology.compactSupportCohomologyι Q X L 1 a₀) =
      relativeCohomologyInclusion Q X A 1 a₀ :=
    ConcreteCategory.congr_hom (CompactSupportCohomology.compactSupportCohomologyι_forget Q X L 1) a₀
  have hm : a ∈ LinearMap.range (relativeCohomologyInclusion Q X A 1).hom := by
    exact ⟨a₀, hForget.symm.trans
      (congrArg (CompactSupportCohomology.compactSupportedCohomologyForget Q X 1) hEncode.symm)⟩
  have hI : singularHomologyPushforward (R := ℚ) iv 1 v =
      singularHomologyPushforward (R := ℚ) (subspaceInclusion X A) 1
        (singularHomologyPushforward (R := ℚ) f 1 v) := by
    rw [← hF]
    let F : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
      TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 1
    change F.map (f ≫ subspaceInclusion X A) v = F.map (subspaceInclusion X A) (F.map f v)
    rw [F.map_comp, ConcreteCategory.comp_apply]
  rw [hI]
  exact relativeCohomology_evaluation_subspace Q X A 1 _ a hm

#print axioms poincareIntersection_eq_zero_of_disjoint_open

end

end MumfordUpstream

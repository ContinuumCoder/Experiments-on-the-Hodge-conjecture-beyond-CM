import OAI.AlgebraicGeometry.Comparison.Betti.Godement.TotalQuasiIso

/-! Exact horizontal edge comparisons transport through an additive functor
that preserves homology and reflects isomorphisms. -/

namespace Mumford.ReflectHorizontalEdgeQuasiIso

open CategoryTheory Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Cech.UpNatHorizontalEdge.HomologicalComplex₂

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev c := ComplexShape.up ℕ

variable (C : Type*) [Category* C] [Preadditive C] [HasCoproducts.{0} C]
  [CategoryWithHomology C]

def HorizontalEdgeQuasiIso : Prop :=
  ∀ (B : HomologicalComplex₂ C c c) (K : CochainComplex C ℕ)
    (e : ∀ p, K.X p ⟶ (B.X p).X 0)
    (he : ∀ p q, c.Rel p q → e p ≫ (B.d p q).f 0 = K.d p q ≫ e q)
    (w : ∀ p, e p ≫ (B.X p).d 0 1 = 0),
    (∀ p, (ShortComplex.mk (e p) ((B.X p).d 0 1) (w p)).Exact) →
    (∀ p, Mono (e p)) → (∀ p q, (B.X p).ExactAt (q+1)) →
    QuasiIso (totalUpNatHorizontalEdge B K e he w)

variable {C} {D : Type*} [Category* D] [Preadditive D] [HasCoproducts.{0} D]
  [CategoryWithHomology D]

theorem reflect (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
    [F.PreservesMonomorphisms]
    (hD : HorizontalEdgeQuasiIso D) : HorizontalEdgeQuasiIso C := by
  intro B K e he w haug hmono hrows
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (totalUpNatHorizontalEdge B K e he w) F).mp
  let N := TotalComplexFunctor.mapBicomplex F B
  have haug' (p : ℕ) : (ShortComplex.mk (F.map (e p)) ((N.X p).d 0 1)
      (TotalComplexEdge.mappedHorizontalAugmentation_comp_d F B K e w p)).Exact := (haug p).map F
  have hmono' (p : ℕ) : Mono (F.map (e p)) := by
    let := hmono p
    exact F.map_mono (e p)
  have hrows' (p q : ℕ) : (N.X p).ExactAt (q+1) := by
    have h := ((B.X p).exactAt_iff' q (q+1) (q+2) (by simp) (by simp)).mp (hrows p q)
    exact ((N.X p).exactAt_iff' q (q+1) (q+2) (by simp) (by simp)).mpr (h.map F)
  let : QuasiIso (TotalComplexEdge.mappedHorizontalEdge F B K e he w) :=
    hD N ((F.mapHomologicalComplex c).obj K) (fun p => F.map (e p))
      (TotalComplexEdge.mappedHorizontalAugmentation_comm F B K e he)
      (TotalComplexEdge.mappedHorizontalAugmentation_comp_d F B K e w) haug' hmono' hrows'
  let : IsIso (TotalComplexFunctor.totalComparison F B) :=
    (TotalAdditiveFunctor.totalComparisonIsoOfAdditive F B).isIso_hom
  rw [← TotalComplexEdge.mappedHorizontalEdge_comp_totalComparison F B K e he w]
  exact quasiIso_comp _ _

#print axioms reflect

end
end Mumford.ReflectHorizontalEdgeQuasiIso

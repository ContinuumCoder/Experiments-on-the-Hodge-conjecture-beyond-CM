import MumfordUpstream.ProjectiveSimplicialRestrictionKernel

/-! The kernel of restriction to a smooth projective simplicial diagram
respects the native Hodge decomposition in every degree at least two. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory
open OAI
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2600000

theorem projectivePullback_mem_hodgePiece {X Y : SmoothProjectivePresentation}
    (f : X.toOver ⟶ Y.toOver) (n : ℕ) (i : Bidegree n)
    {a : Y.complexCohomology n} (ha : a ∈ hodgePiece Y n i) :
    schemeBettiMap (ModuleCat.of ℂ ℂ) n f a ∈ hodgePiece X n i := by
  rw [hodgePiece_eq_image] at ha ⊢
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨componentClosedPullback f n u, componentSmoothPullback_pure f i u.val hu,
    componentClosedPullback_Betti_class f n u⟩

theorem projectivePullback_hodgeSummands {X Y : SmoothProjectivePresentation}
    (f : X.toOver ⟶ Y.toOver) (n : ℕ)
    (a : Bidegree (n+1) → Y.complexCohomology (n+1))
    (ha : ∀ i, a i ∈ hodgePiece Y (n+1) i)
    (hZero : schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1) f (∑ i, a i) = 0) :
    ∀ i, schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1) f (a i) = 0 := by
  classical
  let : ∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace :=
    fun _ => borel _
  let : ∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace :=
    fun _ => ⟨rfl⟩
  let H := hodgePiece X (n+1)
  let a' (i : Bidegree (n+1)) : H i :=
    ⟨schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1) f (a i),
      projectivePullback_mem_hodgePiece f (n+1) i (ha i)⟩
  let w := ∑ i, DirectSum.lof ℂ (Bidegree (n+1)) (fun j => ↥(H j)) i (a' i)
  have hw : w = 0 := by
    apply (hodge_decomposition_positive X n).injective
    change DirectSum.coeLinearMap H w = _
    rw [map_zero]
    simp only [w,map_sum,DirectSum.coeLinearMap_lof]
    have hs := map_sum (schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1) f).hom a Finset.univ
    exact hs.symm.trans hZero
  intro i
  have hi := congrArg (DirectSum.component ℂ (Bidegree (n+1)) (fun j => ↥(H j)) i) hw
  have hEval : (DirectSum.component ℂ (Bidegree (n+1)) (fun j => ↥(H j)) i) w = a' i := by
    dsimp only [w]
    rw [map_sum]
    calc
      _ = (DirectSum.component ℂ (Bidegree (n+1)) (fun j => ↥(H j)) i)
          (DirectSum.lof ℂ (Bidegree (n+1)) (fun j => ↥(H j)) i (a' i)) := by
            apply Finset.sum_eq_single i
            · intro j _ hj
              change (DFinsupp.single (β := fun j => ↥(H j)) j (a' j)) i = 0
              exact DFinsupp.single_eq_of_ne (Ne.symm hj)
            · simp
      _ = a' i := by
        change (DFinsupp.single (β := fun j => ↥(H j)) i (a' i)) i = a' i
        exact DFinsupp.single_eq_same
  rw [hEval,map_zero] at hi
  exact congrArg Subtype.val hi

theorem projectiveSimplicialRestriction_hodgeKernel
    (S : SimplicialObject SmoothProjectiveSchemeCat) (X : SmoothProjectivePresentation)
    (f : (projectionCover S).toOver ⟶ X.toOver)
    (hAug : simplicialProjectiveAugmentation S X f ≫ (projectiveDeRhamDoubleComplex S).d 0 1 = 0)
    (n : ℕ) (a : Bidegree (n+1+1) → X.complexCohomology (n+1+1))
    (ha : ∀ i, a i ∈ hodgePiece X (n+1+1) i)
    (hZero : projectiveSimplicialRestriction S X f hAug (n+1+1) (∑ i, a i) = 0) :
    ∀ i, projectiveSimplicialRestriction S X f hAug (n+1+1) (a i) = 0 := by
  let : ∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace :=
    fun _ => borel _
  let : ∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace :=
    fun _ => ⟨rfl⟩
  have hPull := (projectiveSimplicialRestriction_eq_zero_iff S X f hAug n _).mp hZero
  intro i
  exact (projectiveSimplicialRestriction_eq_zero_iff S X f hAug n _).mpr
    (projectivePullback_hodgeSummands f (n+1) a ha hPull i)

#print axioms projectiveSimplicialRestriction_hodgeKernel

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential

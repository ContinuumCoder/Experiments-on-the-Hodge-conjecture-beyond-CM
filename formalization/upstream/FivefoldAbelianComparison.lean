import MumfordUpstream.FivefoldKernelPullback
import MumfordUpstream.BranchGysin
import MumfordUpstream.AbelianProducts

/-! # The auxiliary abelian product and its actual five-factor pullback -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual map to the auxiliary abelian product induced from the five
pointed factor maps. These are the Abel–Jacobi projection and elliptic
isogenies when the cyclic-cover model supplies them. -/
def auxiliaryComparison {X : Variety} (C : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (C i).toOver)
    (B E : AbelianVariety) (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B E i).toOver) :
    X.toOver ⟶ (auxiliaryProduct B E).toOver :=
  (finiteProductIsLimit 4 (auxiliaryFactor B E)).lift (Fan.mk X.toOver fun i => pr i ≫ g i)

theorem auxiliaryComparison_proj {X : Variety} (C : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (C i).toOver)
    (B E : AbelianVariety) (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B E i).toOver) (i : Fin 5) :
    auxiliaryComparison C pr B E g ≫ factorProjection 4 (auxiliaryFactor B E) i = pr i ≫ g i :=
  (finiteProductIsLimit 4 (auxiliaryFactor B E)).fac _ (Discrete.mk i)

/-- On the ordered component of H⁵, the auxiliary comparison is the cup
of the five true degree-one pullbacks. -/
theorem auxiliaryComparison_pullback_fiveFactorCup {X : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, X.toOver ⟶ (C i).toOver) (B E : AbelianVariety)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (v : ∀ i, (auxiliaryFactor B E i).variety.rationalCohomology 1) :
    pullback (auxiliaryComparison C pr B E g) 5
      (fiveFactorCup (fun i => (auxiliaryFactor B E i).variety) (factorProjection 4 (auxiliaryFactor B E)) v) =
    fiveFactorCup C pr (fun i => pullback (g i) 1 (v i)) :=
  fiveFactorCup_pullback C _ pr _ _ g (auxiliaryComparison_proj C pr B E g) v

private theorem finiteProduct_complexDimension (n : ℕ) (A : Fin (n + 1) → AbelianVariety) :
    (finiteProduct n A).variety.complexDimension = ∑ i, (A i).variety.complexDimension := by
  induction n with
  | zero => simp [finiteProduct]
  | succ n ih =>
    change (nativeProduct (A 0).variety (finiteProduct n (fun i => A i.succ)).variety).complexDimension = _
    rw [nativeProduct_dim, ih]
    exact (Fin.sum_univ_succ (fun i => (A i).variety.complexDimension)).symm

/-- The three sixfolds and two elliptic curves give the native
twenty-dimensional source of the normalized exterior cube. -/
theorem auxiliaryProduct_complexDimension (B E : AbelianVariety)
    (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1) :
    (auxiliaryProduct B E).variety.complexDimension = 20 := by
  rw [auxiliaryProduct, finiteProduct_complexDimension]
  norm_num [Fin.sum_univ_succ, auxiliaryFactor, hB, hE]

/-- Precompose a genuine fivefold kernel with the factorwise comparison
to the auxiliary abelian source, giving an actual codimension-eighteen
kernel with the indicated action. -/
theorem exists_auxiliaryKernel_precompose {X A : Variety} (C : Fin 5 → Variety)
    (pr : ∀ i, X.toOver ⟶ (C i).toOver) (B E : AbelianVariety)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (hX : X.complexDimension = 5) (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) (z : RationalDimensionCycle (nativeProduct X A) 3) :
    let Y := (auxiliaryProduct B E).variety
    ∃ w : RationalDimensionCycle (nativeProduct Y A) 18,
      rationalGradedCycleAction (nativeProductFst Y A) (nativeProductSnd Y A) 18 5 1 n
        (by have hY := auxiliaryProduct_complexDimension B E hB hE; rw [nativeProduct_dim, hY]; omega) hA w =
      (rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, hX]; omega) hA z).comp (pullback (auxiliaryComparison C pr B E g) 5) :=
  exists_fivefold_kernel_precompose_pullback (auxiliaryComparison C pr B E g) hX 18
    (auxiliaryProduct_complexDimension B E hB hE) n hA z

#print axioms auxiliaryComparison_pullback_fiveFactorCup
#print axioms auxiliaryProduct_complexDimension
#print axioms exists_auxiliaryKernel_precompose

end

end Mumford.Betti

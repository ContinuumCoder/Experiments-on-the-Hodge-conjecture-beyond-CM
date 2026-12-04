import MumfordUpstream.CubicSphereBoxPolePeriod
import MumfordUpstream.HolomorphicDimensionVanishing
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.CoefficientMem
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.CoefficientRestriction
import OAI.Analysis.DifferentialForms.Manifold.LocalNormedFormEquivalence
import Mathlib.Topology.Algebra.Group.Matrix

/-! The scalar pole coefficient as an actual holomorphic differential
form in the pinned de Rham and singular-cohomology comparison. -/

namespace MumfordUpstream.CubicAnalyticJets

open HomologicalComplex MeasureTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldCubeIntegration
open scoped ContDiff Manifold

noncomputable section
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev E (n : ℕ) := Fin n → ℂ

theorem continuous_complexMatrixDet (n : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) := by
  classical
  simp_rw [Matrix.det_apply']
  exact continuous_finsetSum _ (fun s _ => continuous_const.mul
    (continuous_finsetProd _ (fun i _ => (continuous_apply i).comp (continuous_apply (s i)))))

private def realCoordinateAlternating (n : ℕ) : E n [⋀^Fin n]→ₗ[ℝ] ℂ where
  toMultilinearMap := (Pi.basisFun ℂ (Fin n)).det.toMultilinearMap.restrictScalars ℝ
  map_eq_zero_of_eq' v _ _ he hn := (Pi.basisFun ℂ (Fin n)).det.map_eq_zero_of_eq v he hn

/-- Complex coordinate volume as a complex-valued continuous alternating
form on the real tangent space. -/
def complexCoordinateVolume (n : ℕ) : Basic.FormValue (E n) n :=
  { realCoordinateAlternating n with
    cont := by
      change Continuous (fun v : Fin n → E n => realCoordinateAlternating n v)
      have he : (fun v : Fin n → E n => realCoordinateAlternating n v) =
          fun v => (Matrix.of v).det := by
        funext v
        change (Pi.basisFun ℂ (Fin n)).det v = _
        exact Pi.basisFun_det_apply v
      rw [he]
      exact (continuous_complexMatrixDet n).comp (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)) }

theorem complexCoordinateVolume_apply (n : ℕ) (v : Fin n → E n) :
    complexCoordinateVolume n v = (Matrix.of v).det := Pi.basisFun_det_apply v

theorem complexCoordinateVolume_bidegree (n : ℕ) :
    Bidegree.HasBidegree (E n) n 0 (complexCoordinateVolume n) := by
  intro z v
  change (Pi.basisFun ℂ (Fin n)).det (fun i => (z : ℂ) • v i) =
    Bidegree.bidegreeCharacter n 0 z * (Pi.basisFun ℂ (Fin n)).det v
  rw [Bidegree.bidegreeCharacter, pow_zero, mul_one, AlternatingMap.map_smul_univ,
    smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The actual holomorphic form specified by a scalar in the complex
coordinate volume on a Euclidean open chart. -/
def scalarCoordinateHolomorphicForm {n : ℕ} (W : Opens (E n)) (a : E n → ℂ)
    (ha : ContDiffOn ℂ ∞ a (W : Set (E n))) : Holomorphic.DeRhamComplex.forms (E n) W n :=
  Holomorphic.CoefficientMem.holomorphicCoefficientsToForm W n
    ⟨fun x => a x.val • complexCoordinateVolume n, by
      constructor
      · intro x
        exact (Bidegree.pureBidegreeSubmodule (E n) n 0).smul_mem
          (a x.val) (complexCoordinateVolume_bidegree n)
      · apply (ha.smul (contDiffOn_const : ContDiffOn ℂ ∞
          (fun _ : E n => complexCoordinateVolume n) (W : Set (E n)))).congr
        intro x hx
        exact OpenD.openFormExtension_apply W _ ⟨x,hx⟩⟩

/-- The actual OAI smooth form evaluates by the complex determinant
in the tangent coordinates used by cube integration. -/
theorem scalarCoordinateHolomorphicForm_eval {n : ℕ} (W : Opens (E n)) (a : E n → ℂ)
    (ha : ContDiffOn ℂ ∞ a (W : Set (E n))) (x : W)
    (v : Fin n → TangentSpace 𝓘(ℝ, E n) x) :
    Holomorphic.DeRhamComplex.inclusion (E n) W n (scalarCoordinateHolomorphicForm W a ha) x v =
      a x.val * (Matrix.of (fun i j =>
        mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (Subtype.val : W → E n) x (v j) i)).det := by
  rw [scalarCoordinateHolomorphicForm, Holomorphic.CoefficientMem.holomorphicCoefficientsToForm_inclusion,
    OpenEquivalence.smoothOpenManifoldEquiv_apply]
  rw [LocalNormedFormEquivalence.openTangentEquiv_eq_intrinsic]
  let w (j : Fin n) : E n := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (Subtype.val : W → E n) x (v j)
  change a x.val * complexCoordinateVolume n w = a x.val * (Matrix.of (fun i j => w j i)).det
  calc
    _ = a x.val * (Matrix.of w).det :=
      congrArg (fun z : ℂ => a x.val*z) (complexCoordinateVolume_apply n w)
    _ = a x.val * (Matrix.of w).transpose.det :=
      congrArg (fun z : ℂ => a x.val*z) (Matrix.det_transpose _).symm
    _ = _ := rfl

/-- Scalar-coordinate forms commute with restriction of the open chart. -/
theorem scalarCoordinateHolomorphicForm_restrict {n : ℕ} {W U : Opens (E n)} (h : U ≤ W)
    (a : E n → ℂ) (ha : ContDiffOn ℂ ∞ a (W : Set (E n))) :
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
      (contMDiff_inclusion (I := 𝓘(ℂ, E n)) h) n (scalarCoordinateHolomorphicForm W a ha) =
    scalarCoordinateHolomorphicForm U a (ha.mono h) := by
  unfold scalarCoordinateHolomorphicForm
  rw [← Holomorphic.CoefficientRestriction.holomorphicCoefficientsToForm_restrict]
  rfl

/-- A scalar-coordinate top form defines a native closed holomorphic
representative. -/
def scalarCoordinateHolomorphicCocycle {n : ℕ} (W : Opens (E n)) (a : E n → ℂ)
    (ha : ContDiffOn ℂ ∞ a (W : Set (E n))) :
    Representatives.cochainCocycles (Holomorphic.DeRhamComplex.complex (E n) W) n := by
  let h := scalarCoordinateHolomorphicForm W a ha
  refine ⟨h,?_⟩
  apply (Representatives.mem_cochainCocycles_iff _ _ _).mpr
  rw [Holomorphic.DeRhamComplex.complex_d]
  exact MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    (by simp [E]) _

/-- These genuine holomorphic top forms are cocycles in the ordinary
smooth de Rham complex on the same open set. -/
def scalarCoordinateSmoothCocycle {n : ℕ} (W : Opens (E n)) (a : E n → ℂ)
    (ha : ContDiffOn ℂ ∞ a (W : Set (E n))) :
    Representatives.cochainCocycles (ManifoldDeRham.manifoldDeRhamComplex (E n) W) n := by
  let h := scalarCoordinateHolomorphicForm W a ha
  refine ⟨Holomorphic.DeRhamComplex.inclusion (E n) W n h, ?_⟩
  apply (Representatives.mem_cochainCocycles_iff _ _ _).mpr
  rw [ManifoldDeRham.manifoldDeRhamComplex_d_apply,
    ← Holomorphic.DeRhamComplex.inclusion_differential]
  have hZero : Holomorphic.DeRhamComplex.differential (E n) W n h = 0 :=
    MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
      (by simp [E]) _
  exact (congrArg (Holomorphic.DeRhamComplex.inclusion (E n) W (n+1)) hZero).trans (map_zero _)

#print axioms scalarCoordinateHolomorphicForm_eval
#print axioms scalarCoordinateSmoothCocycle
#print axioms scalarCoordinateHolomorphicForm_restrict

end
end MumfordUpstream.CubicAnalyticJets

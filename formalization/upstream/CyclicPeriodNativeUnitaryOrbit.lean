import MumfordUpstream.CubicMarkedPeriodUnitaryOrbit
import MumfordUpstream.CyclicPeriodCompactSignatureCoordinates
import MumfordUpstream.CyclicPeriodPrimitiveRankTransport
import MumfordUpstream.QuaternionPrimitiveHermitianGramIsometry

/-! Reach a certified compact period from a positive vector on the native
primitive module by an actual rational Hermitian isometry. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Matrix Module Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.BallPeriods Mumford.HermitianReflection MumfordUpstream.CyclicPeriodCompactCurve
open Mumford.QuaternionHodgeStructure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Matrix TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

variable (b : CoverType)

private abbrev K := PrimitiveDeckField b
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) :=
  (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev J := compactPrimitiveBettiInclusion b
private abbrev X (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := schemePointSpace (compactPeriodOver b p hp)

private theorem gram_unitary_of_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ι ≃ κ) (A : Matrix ι ι (K b)) (a : K b) (ha : a ≠ 0)
    (U : Matrix κ κ (K b))
    (hU : Uᴴ * Matrix.reindex q q (a • A) * U = Matrix.reindex q q (a • A)) :
    let T := Matrix.reindex q.symm q.symm U
    Tᴴ * A * T = A := by
  intro T
  let r := Matrix.reindexAlgEquiv (K b) (K b) q.symm
  have h : r (Uᴴ * Matrix.reindex q q (a • A) * U) = r (Matrix.reindex q q (a • A)) := congrArg r hU
  have hr (B : Matrix κ κ (K b)) : r Bᴴ = (r B)ᴴ := rfl
  have haA : r (Matrix.reindex q q (a • A)) = a • A := by
    ext i j
    simp [r,Matrix.reindex_apply]
  rw [map_mul,map_mul,hr,haA,Matrix.mul_smul,Matrix.smul_mul] at h
  ext i j
  have he := congrArg (fun B : Matrix ι ι (K b) => B i j) h
  exact mul_left_cancel₀ ha he

/-- The analytic open of certified curves can be reached from every
positive primitive vector in the selected deck character. The point is
moved by the base change of a native rational Hermitian isometry. -/
theorem exists_certified_compact_period_of_positive_native_vector
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambda₀ : ℂ) (x₀ : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambda₀ x₀).points
      ∃ hp : Function.Injective p,
        ∀ v : Complexification (V b p hp ζ hζ),
          J b p hp ζ hζ v ∈ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ →
          0 < (compactPeriodCupForm b p hp (J b p hp ζ hζ v) (J b p hp ζ hζ v)).re →
          ∃ s : Fin 5 → ℂ,
            let t := fixedBranchSlice a lambda₀ (x₀+s)
            ∃ hq : Function.Injective t.points,
              restriction.certifies t ∧
              ∃ (g : X b p hp ≃ₜ X b t.points hq) (α : compactPeriodBettiH1 b t.points hq)
                (U : V b p hp ζ hζ ≃ₗ[K b] V b p hp ζ hζ),
              α ≠ 0 ∧ α ∈ (compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ∧
              α ∈ compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ ∧
              Module.finrank ℂ ((compactPeriodVariety b t.points hq).pureBettiSubspace 1 0 ⊓
                compactPeriodDeckEigenspace b t.points hq ζ hζ ζ⁻¹ : Submodule ℂ (compactPeriodBettiH1 b t.points hq)) = 1 ∧
              (∀ z, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom z) =
                schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hq ζ hζ).hom (g z)) ∧
              (∀ x y, compactPrimitiveHermitian b p hp ζ hζ (U x) (U y) =
                compactPrimitiveHermitian b p hp ζ hζ x y) ∧
              ∃ c : ℂ, c ≠ 0 ∧ J b p hp ζ hζ ((U.toLinearMap.restrictScalars ℚ).baseChange ℂ v) =
                c • Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α := by
  obtain ⟨a,l,x₀,hp,hOrbit⟩ :=
    exists_rational_unitary_into_certified_compact_period b ζ hζ hRoot restriction
  let p := (fixedBranchSlice a l x₀).points
  have hRank : finrank (K b) (V b p hp ζ hζ) = 6 :=
    compactPrimitiveDeck_finrank_six_all b p hp ζ hRoot
  let : FiniteDimensional (K b) (V b p hp ζ hζ) := Module.finite_of_finrank_pos (by rw [hRank]; decide)
  let f := Module.finBasisOfFinrankEq (K b) (V b p hp ζ hζ) hRank
  obtain ⟨H,Hi,B,Bi,φ,r,L,hH,hHi,hHL,hHR,hBL,hBR,hB,⟨ε,hε,hεH⟩,hr,hMetric,hL,hAction⟩ :=
    exists_compactPeriod_signature_coordinates_with_action b p hp ζ hζ hRoot f
  refine ⟨a,l,x₀,hp,?_⟩
  intro v hv hPos
  let u := φ.symm ⟨J b p hp ζ hζ v,hv⟩
  have hu : (φ u).val = J b p hp ζ hζ v := congrArg Subtype.val (φ.apply_symm_apply _)
  have huPos : 0 < (form signature u u).re := by
    rw [← hu,hMetric] at hPos
    exact pos_of_mul_pos_right hPos hr.le
  obtain ⟨x,d,hBall,hd,huEq⟩ := exists_normalized_of_positive_signature u huPos
  obtain ⟨M,s,hM,hq,hCert,g,α,hα,hαP,hαE,hOne,hg,c,hc,hMatch⟩ :=
    hOrbit H Hi hH hHi hHL hHR B Bi hBL hBR hB φ r hr hMetric x hBall
  let q := primitivePeriodBallIndex
  let A := compactPrimitiveHermitianGram b p hp ζ hζ f
  let U₀ := Matrix.reindex q.symm q.symm (M : Matrix (Index (Fin 5)) (Index (Fin 5)) (K b))
  have hUd : U₀.det ≠ 0 := by
    rw [Matrix.det_reindex_self]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit M)))
  have hU₀ : U₀ᴴ*A*U₀ = A := by
    rw [Matrix.star_eq_conjTranspose,hεH] at hM
    exact gram_unitary_of_reindex b q A _ ((map_ne_zero (algebraMap ℚ (K b))).mpr hε) _ hM
  obtain ⟨U,hUM,hU⟩ := compactPrimitiveHermitian_isometry_of_unitary_matrix b p hp ζ hζ f U₀ hUd hU₀
  have hMnative : Matrix.reindex q q (LinearMap.toMatrix f f U.toLinearMap) = (M : Matrix _ _ (K b)) := by
    rw [hUM]
    ext i j
    simp [U₀,Matrix.reindex_apply]
  have hvLift : v = d • L (normalized x) := by
    apply compactPrimitiveBettiInclusion_injective b p hp ζ hζ
    rw [map_smul,hL,← hu,huEq,map_smul,Submodule.coe_smul]
  refine ⟨s,hq,hCert,g,α,U,hα,hαP,hαE,hOne,hg,hU,d*c,mul_ne_zero hd hc,?_⟩
  rw [hvLift,map_smul,map_smul,hAction,hMnative,hMatch,smul_smul]

#print axioms exists_certified_compact_period_of_positive_native_vector

end

end MumfordUpstream.CubicAmbientTopology

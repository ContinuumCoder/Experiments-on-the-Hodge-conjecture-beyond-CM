import MumfordUpstream.CubicCertifiedMarkedCompactHodgeRatios
import MumfordUpstream.CyclicPeriodCompactMarkingExtension

/-! The original open period ratios in a single reference compact Betti space. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The compact normalizations on a certified period open have deck-equivariant
markings by one proper reference curve. The original ratios are the evaluations
of the pulled-back compact Hodge class on six fixed rational homology classes. -/
theorem exists_certified_open_ratios_in_fixed_compactBettiSpace (b : CoverType)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      ∃ (hp₀ : Function.Injective p) (W : Fin 6 → ClosedPeriodWord b p)
        (U : Set (Fin 5 → ℂ)),
        IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e : Fin 5 → ℂ,
          let t := fixedBranchSlice a lambdaValue (x + e)
          ∃ hp : Function.Injective t.points,
            restriction.certifies t ∧
            cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
              range (movingSectionAmbientPoint t.rows t.gamma) ∧
            let P₀ := schemePointSpace (compactPeriodOver b p hp₀)
            let P := schemePointSpace (compactPeriodOver b t.points hp)
            ∃ E : P₀ ≃ₜ P,
              (∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (u : P₀),
                E (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp₀ ζ hζ).hom u) =
                  schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hp ζ hζ).hom (E u)) ∧
              ∃ α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) P 1,
                let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
                  (ModuleCat.of ℂ ℂ) P 1).hom α
                αC ∈ Target.projectiveBettiHodgeFiltration
                  (compactPeriodSmoothProjectivePresentation b t.points hp) 1 1 ∧
                (∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1),
                  (compactPeriodBettiH1Deck b t.points hp ζ hζ).hom αC = ζ⁻¹ • αC) ∧
                let α₀C := Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo E).hom 1 αC
                (∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1),
                  (compactPeriodBettiH1Deck b p hp₀ ζ hζ).hom α₀C = ζ⁻¹ • α₀C) ∧
                let α₀ := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℂ) (TopCat.isoOfHomeo E).hom 1 α
                let ev (i : Fin 6) := Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P₀ 1 α₀
                  ((W i).singularClass (R := ℚ) (compactPeriodPathInclusion b p hp₀))
                ev 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev i) 0 = y := by
  obtain ⟨a,lambdaValue,x,W,U,hp₀,hOpen,hU,hImage⟩ :=
    exists_certified_open_ratios_from_marked_compactHodgeClasses b restriction
  let p := (fixedBranchSlice a lambdaValue x).points
  let P₀ := schemePointSpace (compactPeriodOver b p hp₀)
  let j₀ : unbranchedPeriodSpace b p ⟶ P₀ := compactPeriodPathInclusion b p hp₀
  refine ⟨a,lambdaValue,x,hp₀,W,U,hOpen,hU,?_⟩
  intro y hy
  obtain ⟨e,hp,hCert,hJac,H,V,hDeck,hV,α,hα,hαDeck,hNonzero,hRatio,_⟩ := hImage y hy
  let t := fixedBranchSlice a lambdaValue (x + e)
  let P := schemePointSpace (compactPeriodOver b t.points hp)
  let j : unbranchedPeriodSpace b t.points ⟶ P := unbranchedPeriodInclusion b t.points hp
  obtain ⟨E,hE,hEdeck⟩ := exists_compactPeriodHomeomorph_extend b hp₀ hp H
  have hequiv (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (u : P₀) :
      E (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp₀ ζ hζ).hom u) =
        schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hp ζ hζ).hom (E u) :=
    hEdeck ζ hζ (hDeck ζ hζ) u
  let g : P₀ ⟶ P := (TopCat.isoOfHomeo E).hom
  let C := ModuleCat.of ℂ ℂ
  let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) C P 1).hom α
  have hReferenceDeck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
      (compactPeriodBettiH1Deck b p hp₀ ζ hζ).hom (Functor.singularCohomologyPullback C g 1 αC) =
        ζ⁻¹ • Functor.singularCohomologyPullback C g 1 αC := by
    let D₀ := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp₀ ζ hζ).hom
    let D₁ := schemeComplexPointsFunctor.map (compactPeriodDeckOver b t.points hp ζ hζ).hom
    have hComp : D₀ ≫ g = g ≫ D₁ := by
      apply TopCat.ext
      intro u
      exact hequiv ζ hζ u
    have hD₁ : Functor.singularCohomologyPullback C D₁ 1 αC = ζ⁻¹ • αC := by
      exact hαDeck ζ hζ
    rw [compactPeriodBettiH1Deck_hom]
    change Functor.singularCohomologyPullback C D₀ 1 (Functor.singularCohomologyPullback C g 1 αC) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp, hComp,
      Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply, hD₁, map_smul]
  have hj : (TopCat.isoOfHomeo H).hom ≫ j = j₀ ≫ g := by
    apply TopCat.ext
    intro z
    exact (hE z).symm
  have hTransport (i : Fin 6) : (V i).singularClass (R := ℚ) j =
      singularHomologyPushforward (R := ℚ) g 1 ((W i).singularClass (R := ℚ) j₀) := by
    calc
      _ = singularHomologyPushforward (R := ℚ) ((TopCat.isoOfHomeo H).hom ≫ j) 1
          ((W i).singularClass (R := ℚ) (𝟙 _)) := hV i
      _ = singularHomologyPushforward (R := ℚ) (j₀ ≫ g) 1
          ((W i).singularClass (R := ℚ) (𝟙 _)) :=
        congrArg (fun d : unbranchedPeriodSpace b p ⟶ P =>
          singularHomologyPushforward (R := ℚ) d 1 ((W i).singularClass (R := ℚ) (𝟙 _))) hj
      _ = (W i).singularClass (R := ℚ) (j₀ ≫ g) :=
        ((W i).singularClass_pushforward (R := ℚ) (𝟙 _) (j₀ ≫ g)).trans
          (congrArg (W i).singularClass (Category.id_comp (j₀ ≫ g)))
      _ = _ := ((W i).singularClass_pushforward (R := ℚ) j₀ g).symm
  let Q := ModuleCat.of ℚ ℂ
  let α₀ := Functor.singularCohomologyPullback Q g 1 α
  let ev₀ (i : Fin 6) := Evaluation.singularEvaluation Q P₀ 1 α₀ ((W i).singularClass (R := ℚ) j₀)
  let ev (i : Fin 6) := Evaluation.singularEvaluation Q P 1 α ((V i).singularClass (R := ℚ) j)
  have he (i : Fin 6) : ev₀ i = ev i := by
    change Evaluation.singularEvaluation Q P₀ 1 (Functor.singularCohomologyPullback Q g 1 α)
      ((W i).singularClass (R := ℚ) j₀) = _
    rw [singularEvaluation_naturality, ← hTransport i]
  refine ⟨e,hp,hCert,hJac,E,hequiv,α,hα,hαDeck,hReferenceDeck,?_⟩
  change ev₀ 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev₀ i) 0 = y
  refine ⟨fun h => hNonzero ((he 0).symm.trans h),?_⟩
  have hRatio' : normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev i) 0 = y := hRatio
  funext i
  change ev₀ i.succ / ev₀ 0 = y i
  rw [he,he]
  exact congrFun hRatio' i

#print axioms exists_certified_open_ratios_in_fixed_compactBettiSpace

end

end MumfordUpstream.CubicAmbientTopology

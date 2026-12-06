import MumfordUpstream.CurvePunctureHomeomorphExtension
import MumfordUpstream.CyclicPeriodFiniteComplement
import MumfordUpstream.CyclicPeriodAnalyticBettiRestriction
import MumfordUpstream.CyclicPeriodDimension
import OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness

/-! A marking of the analytic unbranched period covers extends to their
native compact complex-point spaces and retains deck equivariance. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace
open Mumford.Cubic Mumford.CyclicPeriodField Mumford.CurveConstantExtension
open MumfordUpstream.CurveFinitePunctures
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType)

private abbrev compactOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Opens (schemePointSpace (compactPeriodOver b p hp)) :=
  ⟨compactPeriodUnbranchedPointSet b p hp, compactPeriodUnbranchedPointSet_isOpen b p hp⟩

private theorem compactOpen_connectedBasis (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    HasConnectedPreimageBasis (compactOpen b p hp).inclusion' := by
  let X := schemePointSpace (compactPeriodOver b p hp)
  let U := compactOpen b p hp
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : IsIntegral (compactPeriodOver b p hp).left := compactPeriodCurve_isIntegral b p hp
  let : Smooth (compactPeriodOver b p hp).hom := by
    cases b
    · exact compactGaussianStructureMap_smooth p hp
    · exact compactEisensteinStructureMap_smooth p hp
  let E := NativeModel (compactPeriodOver b p hp)
  let : ChartedSpace E X := IntrinsicSmoothSchemeManifold.nativeSmoothSchemeChartedSpace
    (compactPeriodOver b p hp)
  have hE : 1 < Module.rank ℝ E := by
    change 1 < Module.rank ℝ (Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension
      (compactPeriodStructureMap b p hp)) → ℂ)
    rw [compactPeriod_functionFieldDifferentialDimension, ← Module.finrank_eq_rank,
      (LinearEquiv.funUnique (Fin 1) ℝ ℂ).finrank_eq, Complex.finrank_real_complex]
    norm_num
  have hU : ((U : Set X)ᶜ).Finite := compactPeriodUnbranchedPointSet_complement_finite b p hp
  have hBasis := finitePunctures_hasConnectedPreimageBasis_of_rank (X := X) (E := E)
    hE ((U : Set X)ᶜ) hU
  have hOpen : (⟨((U : Set X)ᶜ)ᶜ, hU.isClosed.isOpen_compl⟩ : Opens X) = U :=
    Opens.ext (compl_compl _)
  rwa [hOpen] at hBasis

/-- The actual unbranched cover is dense in the compact normalization. -/
theorem compactPeriodPathInclusion_denseRange (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    DenseRange (unbranchedPeriodInclusion b p hp) := by
  let U := compactOpen b p hp
  have hd := dense_of_connectedPreimageBasis U (compactOpen_connectedBasis b p hp)
  have hRange : Set.range (unbranchedPeriodInclusion b p hp) = (U : Set _) := by
    ext x
    let e := compactPeriodOpenCoordinateHomeomorph b p hp
    constructor
    · rintro ⟨w, rfl⟩
      exact (e w).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  change Dense (Set.range (unbranchedPeriodInclusion b p hp))
  rwa [hRange]

variable {p q : IncidenceIndex → ℂ} (hp : Function.Injective p) (hq : Function.Injective q)

/-- A homeomorphism of the two actual unbranched covers extends to their
compact normalizations. Every deck commutation relation on the open
also holds for the extension. -/
theorem exists_compactPeriodHomeomorph_extend (e : unbranchedCover b p ≃ₜ unbranchedCover b q) :
    ∃ E : schemePointSpace (compactPeriodOver b p hp) ≃ₜ schemePointSpace (compactPeriodOver b q hq),
      (∀ z : unbranchedCover b p,
        E (compactPeriodPathInclusion b p hp z) = compactPeriodPathInclusion b q hq (e z)) ∧
      ∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1),
        (∀ z : unbranchedCover b p,
          e (unbranchedPeriodRotate b p ζ hζ z) = unbranchedPeriodRotate b q ζ hζ (e z)) →
        ∀ x : schemePointSpace (compactPeriodOver b p hp),
          E (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom x) =
            schemeComplexPointsFunctor.map (compactPeriodDeckOver b q hq ζ hζ).hom (E x) := by
  let X := schemePointSpace (compactPeriodOver b p hp)
  let Y := schemePointSpace (compactPeriodOver b q hq)
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let : T2Space Y := compactPeriodPoints_t2Space b q hq
  let : CompactSpace X := compactPeriodPoints_compactSpace b p hp
  let : CompactSpace Y := compactPeriodPoints_compactSpace b q hq
  let U := compactOpen b p hp
  let V := compactOpen b q hq
  let P : unbranchedCover b p ≃ₜ U := compactPeriodOpenCoordinateHomeomorph b p hp
  let Q : unbranchedCover b q ≃ₜ V := compactPeriodOpenCoordinateHomeomorph b q hq
  let h : U ≃ₜ V := (P.symm.trans e).trans Q
  obtain ⟨E,hE⟩ := exists_compactHomeomorph_extend U V h
    (compactOpen_connectedBasis b p hp) (compactOpen_connectedBasis b q hq)
    (compactPeriodUnbranchedPointSet_complement_finite b p hp)
    (compactPeriodUnbranchedPointSet_complement_finite b q hq)
  have hPath (z : unbranchedCover b p) :
      E (compactPeriodPathInclusion b p hp z) = compactPeriodPathInclusion b q hq (e z) := by
    change E (P z).val = (Q (e z)).val
    rw [hE (P z)]
    change (Q (e (P.symm (P z)))).val = _
    rw [P.symm_apply_apply]
  refine ⟨E,hPath,?_⟩
  intro ζ hζ hequiv
  let D₀ := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom
  let D₁ := schemeComplexPointsFunctor.map (compactPeriodDeckOver b q hq ζ hζ).hom
  have hDeck (r : IncidenceIndex → ℂ) (hr : Function.Injective r)
      (z : unbranchedCover b r) :
      schemeComplexPointsFunctor.map (compactPeriodDeckOver b r hr ζ hζ).hom
          (compactPeriodPathInclusion b r hr z) =
        compactPeriodPathInclusion b r hr (unbranchedPeriodRotate b r ζ hζ z) := by
    have h := ConcreteCategory.congr_hom (unbranchedPeriodInclusion_deck b r hr ζ hζ) z
    exact h
  have hDense := dense_of_connectedPreimageBasis U (compactOpen_connectedBasis b p hp)
  have heq : EqOn (E ∘ D₀) (D₁ ∘ E) (U : Set X) := by
    intro x hx
    let z := P.symm ⟨x,hx⟩
    have hz : x = compactPeriodPathInclusion b p hp z := by
      change x = (P (P.symm ⟨x,hx⟩)).val
      rw [P.apply_symm_apply]
    change E (D₀ x) = D₁ (E x)
    calc
      _ = E (D₀ (compactPeriodPathInclusion b p hp z)) := congrArg (fun w => E (D₀ w)) hz
      _ = D₁ (E (compactPeriodPathInclusion b p hp z)) := by
        rw [show D₀ (compactPeriodPathInclusion b p hp z) = _ from hDeck p hp z,
          hPath, hPath, show D₁ (compactPeriodPathInclusion b q hq (e z)) = _ from hDeck q hq (e z),
          hequiv z]
      _ = _ := congrArg (fun w => D₁ (E w)) hz.symm
  have hClosed : IsClosed {x : X | (E ∘ D₀) x = (D₁ ∘ E) x} :=
    isClosed_eq (E.continuous.comp D₀.hom.continuous) (D₁.hom.continuous.comp E.continuous)
  exact fun x => closure_minimal heq hClosed (hDense x)

#print axioms exists_compactPeriodHomeomorph_extend

end

end MumfordUpstream.CyclicPeriodCompactCurve

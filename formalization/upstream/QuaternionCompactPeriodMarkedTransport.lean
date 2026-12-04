import MumfordUpstream.QuaternionPrimitivePeriodLine
import MumfordUpstream.CyclicPeriodRationalCupComplexification

/-! Transport an orbit match in the fixed compact reference chart to the
actual algebraic primitive factor of its certified member. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.CyclicPeriodCompactCurve
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable (b : CoverType) {p q : IncidenceIndex → ℂ} (hp : Function.Injective p) (hq : Function.Injective q)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) := compactPeriodVariety b p h
private abbrev X (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) := schemePointSpace (V b p h).toOver
private abbrev P (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) (ζ : ℂ)
    (hζ : ζ ^ b.coverDegree = 1) := compactPeriodRationalPrimitiveProjector b p h ζ hζ
private abbrev J (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) (ζ : ℂ)
    (hζ : ζ ^ b.coverDegree = 1) := compactPrimitiveBettiInclusion b p h ζ hζ

private theorem complex_primitive_marking (g : X b p hp ≃ₜ X b q hq)
    (F : (P b q hq ζ hζ).range →ₗ[ℚ] (P b p hp ζ hζ).range)
    (hF : ∀ x, (F x).val = Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (TopCat.isoOfHomeo g).hom 1 x.val)
    (x : Complexification (P b q hq ζ hζ).range) :
    J b p hp ζ hζ (F.baseChange ℂ x) = Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ)
      (TopCat.isoOfHomeo g).hom 1 (J b q hq ζ hζ x) := by
  let G := (TopCat.isoOfHomeo g).hom
  let R : (V b q hq).complexCohomology 1 →ₗ[ℂ] (V b p hp).complexCohomology 1 :=
    (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) G 1).hom
  change J b p hp ζ hζ (F.baseChange ℂ x) = R (J b q hq ζ hζ x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, compactPrimitiveBettiInclusion_tmul, compactPrimitiveBettiInclusion_tmul,
      map_smul, hF]
    exact congrArg (z • ·) (ConcreteCategory.congr_hom (RationalComplex.rationalToComplexCohomology_naturality G 1) x.val)

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
variable [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]
variable [FiniteDimensional (PrimitiveDeckField b) E] (m : MarkedPeriod E)

private abbrev Aux := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem
private abbrev T := scalarEndomorphism (PrimitiveDeckField b) (primitiveDeckRoot b) (U := E × E)

/-- A marked period match in the reference space gives a rational
Hermitian comparison and an exact marked line in the certified member. -/
theorem markedAuxiliaryPeriod_transport_from_reference (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (hOrient : ∀ σ : Emb E, m.orient σ = true ↔
      σ (algebraMap (PrimitiveDeckField b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (g : X b p hp ≃ₜ X b q hq)
    (hg : ∀ x, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom x) =
      schemeComplexPointsFunctor.map (compactPeriodDeckOver b q hq ζ hζ).hom (g x))
    (α : compactPeriodBettiH1 b q hq) (hα₀ : α ≠ 0) (hαP : α ∈ (V b q hq).pureBettiSubspace 1 0)
    (hαE : α ∈ compactPeriodDeckEigenspace b q hq ζ hζ ζ⁻¹)
    (hOne : finrank ℂ ((V b q hq).pureBettiSubspace 1 0 ⊓ compactPeriodDeckEigenspace b q hq ζ hζ ζ⁻¹ :
      Submodule ℂ (compactPeriodBettiH1 b q hq)) = 1)
    (e : (E × E) ≃ₗ[PrimitiveDeckField b] (P b p hp ζ hζ).range) (c : ℚ) (hc : c ≠ 0)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (PrimitiveDeckField b) c * markedAuxiliaryHermitian b m x y)
    (s : ℂ) (hs : s ≠ 0)
    (hMatch : J b p hp ζ hζ ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ (markedAuxiliaryPeriodVector m)) =
      s • Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1 α) :
    ∃ (e' : (E × E) ≃ₗ[PrimitiveDeckField b] (P b q hq ζ hζ).range) (c' : ℚ),
      c' ≠ 0 ∧ (∀ x y, compactPrimitiveHermitian b q hq ζ hζ (e' x) (e' y) =
        algebraMap ℚ (PrimitiveDeckField b) c' * markedAuxiliaryHermitian b m x y) ∧
      ((Aux m).holomorphic ⊓ Mumford.weightOneCharacter (T b) ζ⁻¹).map
        ((e'.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b q hq ζ hζ := by
  obtain ⟨F,d,hd,hF,hField,_,hHerm⟩ := compactPrimitiveHermitian_scale_of_marking b hp hq ζ hζ g hg
  let FK : (P b q hq ζ hζ).range ≃ₗ[PrimitiveDeckField b] (P b p hp ζ hζ).range :=
    { toEquiv := F.toEquiv
      map_add' := F.map_add
      map_smul' := fun a x => (hField a x).symm }
  let e' := e.trans FK.symm
  have hComp (x : E × E) : F (e' x) = e x := FK.apply_symm_apply _
  refine ⟨e',c / d,div_ne_zero hc hd,?_,?_⟩
  · intro x y
    have h := hHerm (e' x) (e' y)
    rw [hComp,hComp,hIso] at h
    have hdK : algebraMap ℚ (PrimitiveDeckField b) d ≠ 0 := by
      intro hz
      exact hd ((algebraMap ℚ (PrimitiveDeckField b)).injective (hz.trans (map_zero _).symm))
    rw [map_div₀, div_mul_eq_mul_div]
    apply (eq_div_iff hdK).mpr
    rw [mul_comm _ (algebraMap ℚ (PrimitiveDeckField b) d)]
    exact h.symm
  · obtain ⟨y,hy,hLine⟩ := compactPrimitiveLine_span_of_period b q hq ζ hζ hRoot α hα₀ hαP hαE hOne
    let v := markedAuxiliaryPeriodVector m
    let eQ := (e.restrictScalars ℚ).toLinearMap
    let e'Q := (e'.restrictScalars ℚ).toLinearMap
    have hFQ : F.toLinearMap.comp e'Q = eQ := LinearMap.ext hComp
    have he' : F.toLinearMap.baseChange ℂ (e'Q.baseChange ℂ v) = eQ.baseChange ℂ v := by
      have h := congrArg (LinearMap.baseChange ℂ) hFQ
      rw [LinearMap.baseChange_comp] at h
      exact DFunLike.congr_fun h v
    let R : (V b q hq).complexCohomology 1 →ₗ[ℂ] (V b p hp).complexCohomology 1 :=
      (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (TopCat.isoOfHomeo g).hom 1).hom
    have hR : Function.Injective R :=
      ((Functor.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) 1).mapIso (TopCat.isoOfHomeo g).op).toLinearEquiv.injective
    have hMark : e'Q.baseChange ℂ v = s • y := by
      apply compactPrimitiveBettiInclusion_injective b q hq ζ hζ
      apply hR
      have h := complex_primitive_marking b hp hq ζ hζ g F.toLinearMap hF (e'Q.baseChange ℂ v)
      change J b p hp ζ hζ (F.toLinearMap.baseChange ℂ (e'Q.baseChange ℂ v)) = R (J b q hq ζ hζ (e'Q.baseChange ℂ v)) at h
      rw [← h, he', hMatch, map_smul, map_smul, hy]
    exact markedAuxiliaryLine_map_of_vector b m q hq ζ hζ hOrient (e'Q.baseChange ℂ) y hLine s hs hMark

#print axioms markedAuxiliaryPeriod_transport_from_reference

end

end Mumford.QuaternionHodgeStructure

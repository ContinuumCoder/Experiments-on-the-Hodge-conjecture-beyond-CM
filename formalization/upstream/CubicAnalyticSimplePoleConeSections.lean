import MumfordUpstream.CubicAnalyticPoleGlobalVelocity
import MumfordUpstream.CubicAnalyticRelativeEulerCech

/-! # Homogeneous holomorphic sections extracted from actual global simple poles -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open CubicAnalyticRelativeCech CubicAnalyticRelativeLaurent CubicAnalyticRelativeEuler
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff

noncomputable section

abbrev CubicCone := Option (Fin 5) → ℂ

def cubicConePoint : CubicCone →L[ℂ] (ℂ × Fibre) :=
  (ContinuousLinearMap.proj none).prod (ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj (some q))

private theorem some_mem_fibreIndices (p : Fin 5) : some p ∈ fibreIndices (Fin 5) :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

private theorem some_mem_punctures (punctured : Bool) {s : Finset (Fin 5)} {p : Fin 5} (hp : p ∈ s) :
    some p ∈ punctures punctured s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

theorem cubicConePoint_scale (c : ℂ) (x : CubicCone) :
    cubicConePoint (fibreScale (fibreIndices (Fin 5)) c x) =
      ((cubicConePoint x).1, c • (cubicConePoint x).2) := by
  refine Prod.ext ?_ ?_
  · change fibreScale (fibreIndices (Fin 5)) c x none = x none
    simp [fibreScale, fibreIndices]
  · funext j
    change fibreScale (fibreIndices (Fin 5)) c x (some j) = c * x (some j)
    simp [fibreScale, some_mem_fibreIndices]

private def velocityCoordinate (p : Fin 5) (j : Option (Fin 5)) : AmbientModel →L[ℂ] ℂ :=
  match j with
  | none => (ContinuousLinearMap.proj (baseCoord p)).comp (modelToPatch p).toContinuousLinearMap
  | some q => if h : q = p then 0 else
      (ContinuousLinearMap.proj (⟨q.succ, fun e => h (Fin.succ_injective _ e)⟩ : ProjectivePatchIndex p)).comp
        (modelToPatch p).toContinuousLinearMap

private theorem velocityCoordinate_base (p : Fin 5) (v : AmbientModel) :
    velocityCoordinate p none v = (affineVelocity p v).1 := rfl

private theorem velocityCoordinate_fibre (p q : Fin 5) (v : AmbientModel) :
    velocityCoordinate p (some q) v = (affineVelocity p v).2 q := by
  by_cases h : q = p <;> simp [velocityCoordinate, affineVelocity, h]

private abbrev chartWhole (b : Bool) (p : Fin 5) := chartPreimageOpen (b, p) ⊤

private def velocityExtension (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    AmbientModel → AmbientModel :=
  Holomorphic.CoefficientMem.openCoefficientExtension (chartWhole b p) (globalSimplePoleVelocity b p z).val

private theorem velocityExtension_apply (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (x : AmbientModel) :
    velocityExtension b p z x = (globalSimplePoleVelocity b p z).val ⟨x, trivial⟩ :=
  Holomorphic.CoefficientMem.openCoefficientExtension_apply (chartWhole b p) _ ⟨x, trivial⟩

private theorem velocityExtension_differentiable (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    Differentiable ℂ (velocityExtension b p z) := by
  have h : ContDiffOn ℂ ∞ (velocityExtension b p z) univ := (globalSimplePoleVelocity b p z).property
  exact (contDiffOn_univ.mp h).differentiable (by simp)

private def rawWeightedVelocity (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Option (Fin 5)) (d : ℤ) (x : CubicCone) : ℂ :=
  ((-1 : ℂ) ^ p.val * x (some p) ^ d) *
    velocityCoordinate p j (velocityExtension b p z (homogeneousChartLift p (cubicConePoint x)))

private theorem rawWeightedVelocity_differentiableOn (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (z : GloballyRepresentedPoleForms 4 1 ∅) (j : Option (Fin 5)) (d : ℤ) :
    DifferentiableOn ℂ (rawWeightedVelocity b p z j d) (CoordinateDomain punctured s) := by
  let D := CoordinateDomain punctured s
  have hx (x : CubicCone) (h : x ∈ D) : x (some p) ≠ 0 :=
    (mem_laurentCoordinateDomain (punctures punctured s) x).mp h _ (some_mem_punctures punctured hp)
  have h₀ := ((differentiable_apply (𝕜 := ℂ) (some p)).differentiableOn (s := (D : Set CubicCone))).zpow
    (m := d) (Or.inl hx)
  have h₁ : DifferentiableOn ℂ (homogeneousChartLift p ∘ cubicConePoint) D :=
    ((homogeneousChartLift_contDiffOn p 1).differentiableOn (by norm_num)).comp
      cubicConePoint.differentiable.differentiableOn hx
  have h₂ := (velocityExtension_differentiable b p z).comp_differentiableOn h₁
  have h₃ := (velocityCoordinate p j).differentiable.comp_differentiableOn h₂
  exact (h₀.const_mul ((-1 : ℂ) ^ p.val)).mul h₃

private theorem rawWeightedVelocity_scaling (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Option (Fin 5)) (d : ℤ) (c : ℂ) (hc : c ≠ 0) (x : CubicCone) :
    rawWeightedVelocity b p z j d (fibreScale (fibreIndices (Fin 5)) c x) =
      c ^ d * rawWeightedVelocity b p z j d x := by
  unfold rawWeightedVelocity
  rw [cubicConePoint_scale, homogeneousChartLift_smul _ _ _ _ hc]
  simp only [fibreScale, ite_eq_left (some_mem_fibreIndices p), mul_zpow]
  ring

/-- The global numerator gives a genuine holomorphic, fibre-homogeneous
coefficient on every nonvanishing pivot intersection. -/
def weightedVelocitySection (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (z : GloballyRepresentedPoleForms 4 1 ∅) (j : Option (Fin 5)) (d : ℤ) :
    FibreSections punctured s d :=
  ⟨PolynomialHolomorphicSections.AnalyticLocal.functionSectionOfDifferentiable (CoordinateDomain punctured s)
      (rawWeightedVelocity b p z j d) (rawWeightedVelocity_differentiableOn b punctured p s hp z j d),
    fun c hc x => rawWeightedVelocity_scaling b p z j d c hc x.val⟩

theorem weightedVelocitySection_base (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (z : GloballyRepresentedPoleForms 4 1 ∅) (x : CoordinateDomain punctured s) :
    (weightedVelocitySection b punctured p s hp z none (-2)).val.val x =
      simplePoleBaseCoefficient p (cubicConePoint x.val)
        ((globalSimplePoleVelocity b p z).val ⟨homogeneousChartLift p (cubicConePoint x.val), trivial⟩) := by
  change rawWeightedVelocity b p z none (-2) x.val = _
  rw [rawWeightedVelocity, velocityCoordinate_base, velocityExtension_apply, zpow_neg]
  change (-1 : ℂ) ^ p.val * (x.val (some p) ^ (2 : ℕ))⁻¹ * _ =
    (-1 : ℂ) ^ p.val * (x.val (some p))⁻¹ ^ (2 : ℕ) * _
  rw [inv_pow]

theorem weightedVelocitySection_fibre (b punctured : Bool) (p q : Fin 5) (s : Finset (Fin 5))
    (hp : p ∈ s) (z : GloballyRepresentedPoleForms 4 1 ∅) (x : CoordinateDomain punctured s) :
    (weightedVelocitySection b punctured p s hp z (some q) (-1)).val.val x =
      simplePoleFibreCoefficient p (cubicConePoint x.val)
        ((globalSimplePoleVelocity b p z).val ⟨homogeneousChartLift p (cubicConePoint x.val), trivial⟩) q := by
  change rawWeightedVelocity b p z (some q) (-1) x.val = _
  rw [rawWeightedVelocity, velocityCoordinate_fibre, velocityExtension_apply, zpow_neg, zpow_one]
  rfl

#print axioms weightedVelocitySection
#print axioms weightedVelocitySection_base
#print axioms weightedVelocitySection_fibre

end

end MumfordUpstream.CubicAmbientTopology

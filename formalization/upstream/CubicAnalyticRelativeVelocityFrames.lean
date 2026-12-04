import MumfordUpstream.CubicAnalyticRelativeIntersectionCohomology
import MumfordUpstream.CubicAnalyticRelativeEuler
import MumfordUpstream.CubicAnalyticPoleProjectiveVelocity
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SectionManifold

/-! # Holomorphic velocity coordinates on the actual relative chart intersections -/

namespace MumfordUpstream.CubicAnalyticRelativeVelocityFrames

open TopologicalSpace Set
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology
open CubicAmbientTopology CubicRelativePurity
open CubicAnalyticRelativeCharts CubicAnalyticRelativeFrame CubicAnalyticRelativeLaurent
open CubicAnalyticRelativeCech CubicAnalyticRelativeEuler CubicAnalyticRelativeIntersectionCohomology
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

abbrev Domain (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) :=
  chartPreimageOpen (b, p) (relativeAmbientIntersection b punctured s)

private abbrev Normalized (punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) :=
  normalizedDomain (punctures punctured s) (some p)

private abbrev ComplexSections {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Opens E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  ↥(Holomorphic.CoefficientMem.holomorphicSections U F)

private def sectionTransport {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (U : Opens E) (V : Opens F) (e : U ≃ₜ V)
    (he : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ e) (he' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ e.symm) :
    ComplexSections V G ≃ₗ[ℂ] ComplexSections U G where
  toFun f := ⟨f.val ∘ e, (Holomorphic.SectionManifold.holomorphicSection_iff_contMDiff U _).mpr
    (((Holomorphic.SectionManifold.holomorphicSectionContMDiffEquiv V) f).contMDiff.comp he)⟩
  invFun f := ⟨f.val ∘ e.symm, (Holomorphic.SectionManifold.holomorphicSection_iff_contMDiff V _).mpr
    (((Holomorphic.SectionManifold.holomorphicSectionContMDiffEquiv U) f).contMDiff.comp he')⟩
  left_inv f := by apply Subtype.ext; funext x; exact congrArg f.val (e.apply_symm_apply x)
  right_inv f := by apply Subtype.ext; funext x; exact congrArg f.val (e.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def normalizedVelocity (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    ComplexSections (Domain b punctured p s) AmbientModel ≃+
      (NormalizedIndex (some p) → Hol (Normalized punctured p s)) :=
  (Holomorphic.CoefficientMem.holomorphicSectionEquiv (Domain b punctured p s) (normalizedToModel p).symm).toAddEquiv.trans
    ((sectionTransport (Normalized punctured p s) (Domain b punctured p s) (normalizedToModelOnIntersection b punctured p s hp)
      (normalizedToModelOnIntersection_contMDiff b punctured p s hp)
      (normalizedToModelOnIntersection_symm_contMDiff b punctured p s hp)).toAddEquiv.trans
      (Holomorphic.SectionFrames.holomorphicPiSectionsEquiv _ (NormalizedIndex (some p))).toAddEquiv)

private def normalBase (p : Fin 5) : NormalizedIndex (some p) := ⟨none, by simp⟩
private def normalFibre (p : Fin 5) (q : NormalizedIndex p) : NormalizedIndex (some p) :=
  ⟨some q.val, fun e => q.property (Option.some.inj e)⟩

private def splitCoordinates (p : Fin 5) (V : Type) [Add V] :
    (NormalizedIndex (some p) → V) ≃+ (V × (NormalizedIndex p → V)) where
  toFun f := (f (normalBase p), fun j => f (normalFibre p j))
  invFun f i := (Option.rec (motive := fun j => j ≠ some p → V) (fun _ => f.1)
    (fun j hj => f.2 ⟨j, fun e => hj (congrArg some e)⟩) i.val) i.property
  left_inv f := by
    funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem twice_orientHolomorphicFunction {J : Type} [Fintype J] (U : Opens (J → ℂ))
    (p : Fin 5) (f : Hol U) : ((-1 : ℂ) ^ p.val) • (((-1 : ℂ) ^ p.val) • f) = f := by
  apply Subtype.ext
  funext x
  change ((-1 : ℂ) ^ p.val) * (((-1 : ℂ) ^ p.val) * f.val x) = f.val x
  rw [← mul_assoc, show (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val = 1 from by fin_cases p <;> norm_num, one_mul]

private def orientHolomorphicFunction {J : Type} [Fintype J] (U : Opens (J → ℂ)) (p : Fin 5) :
    Hol U ≃+ Hol U where
  toFun f := ((-1 : ℂ) ^ p.val) • f
  invFun f := ((-1 : ℂ) ^ p.val) • f
  left_inv := twice_orientHolomorphicFunction U p
  right_inv := twice_orientHolomorphicFunction U p
  map_add' _ _ := smul_add _ _ _

private theorem pivot_mem_fibres (p : Fin 5) : some p ∈ fibreIndices (Fin 5) :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

private theorem pivot_mem_punctures (punctured : Bool) {s : Finset (Fin 5)} {p : Fin 5} (hp : p ∈ s) :
    some p ∈ punctures punctured s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

private def orientedConeFrame (punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) (d : ℤ) :
    Hol (Normalized punctured p s) ≃+ FibreSections punctured s d :=
  (orientHolomorphicFunction _ p).trans
    (relativeConeFrameEquiv (fibreIndices (Fin 5)) (punctures punctured s) (some p)
      (pivot_mem_fibres p) (pivot_mem_punctures punctured hp) d).symm.toAddEquiv

/-- Holomorphic velocities on the actual relative chart are represented
in the degree −2 base coordinate and the four remaining degree −1 fibre
coordinates, in the orientation of the affine volume. -/
def relativeVelocityFrame (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    ComplexSections (Domain b punctured p s) AmbientModel ≃+
      (FibreSections punctured s (-2) × (NormalizedIndex p → FibreSections punctured s (-1))) :=
  (normalizedVelocity b punctured p s hp).trans ((splitCoordinates p _).trans
    (AddEquiv.prodCongr (orientedConeFrame punctured p s hp (-2))
      (AddEquiv.piCongrRight (fun _ => orientedConeFrame punctured p s hp (-1)))))

def relativeConeVelocityPoint (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (x : CoordinateDomain punctured s) : Domain b punctured p s :=
  normalizedToModelOnIntersection b punctured p s hp
    ⟨CubicAnalyticRelativeFrame.normalizeFibre (fibreIndices (Fin 5)) (some p) x.val,
      normalizeFibre_mem (fibreIndices (Fin 5)) (punctures punctured s) (some p) (pivot_mem_punctures punctured hp)
        x.val x.property⟩

set_option maxHeartbeats 900000 in
theorem relativeConeVelocityPoint_value (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (x : CoordinateDomain punctured s) :
    (relativeConeVelocityPoint b punctured p s hp x).val =
      homogeneousChartLift p (x.val none, fun j => x.val (some j)) := by
  let z := CubicAnalyticRelativeFrame.normalizeFibre (fibreIndices (Fin 5)) (some p) x.val
  change normalizedToModel p z = _
  apply (modelToPatch p).injective
  rw [homogeneousChartLift, ContinuousLinearEquiv.apply_symm_apply]
  unfold normalizedToModel
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  funext j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun q => ?_) j hj
  · intro _
    change normalizedToPatch p z (baseCoord p) = x.val none
    rw [normalizedToPatch_base]
    simp [z, CubicAnalyticRelativeFrame.normalizeFibre, fibreIndices]
  · intro hq
    have hne : q ≠ p := fun e => hq (congrArg Fin.succ e)
    rw [normalizedToPatch_coordinate p q hne]
    change z ⟨some q, fun e => hne (Option.some.inj e)⟩ = x.val (some q) / x.val (some p)
    simp [z, CubicAnalyticRelativeFrame.normalizeFibre, pivot_mem_fibres]

private theorem velocityNormalizedToModel_base (p : Fin 5) (v : AmbientModel) :
    (normalizedToModel p).symm v (normalBase p) = (affineVelocity p v).1 := by
  let z := (normalizedToModel p).symm v
  have h : normalizedToPatch p z = modelToPatch p v := by
    have e := congrArg (modelToPatch p) ((normalizedToModel p).apply_symm_apply v)
    change modelToPatch p ((modelToPatch p).symm (normalizedToPatch p z)) = modelToPatch p v at e
    rwa [ContinuousLinearEquiv.apply_symm_apply] at e
  change z (normalBase p) = modelToPatch p v (baseCoord p)
  rw [← h]
  exact (normalizedToPatch_base p z).symm

private theorem velocityNormalizedToModel_fibre (p : Fin 5) (q : NormalizedIndex p) (v : AmbientModel) :
    (normalizedToModel p).symm v (normalFibre p q) = (affineVelocity p v).2 q.val := by
  let z := (normalizedToModel p).symm v
  have h : normalizedToPatch p z = modelToPatch p v := by
    have e := congrArg (modelToPatch p) ((normalizedToModel p).apply_symm_apply v)
    change modelToPatch p ((modelToPatch p).symm (normalizedToPatch p z)) = modelToPatch p v at e
    rwa [ContinuousLinearEquiv.apply_symm_apply] at e
  change z (normalFibre p q) = (affineVelocity p v).2 q.val
  change z (normalFibre p q) = (if he : q.val = p then 0 else
    modelToPatch p v ⟨q.val.succ, fun k => he (Fin.succ_injective _ k)⟩)
  rw [dite_eq_right q.property, ← h]
  exact (normalizedToPatch_coordinate p q.val q.property z).symm

set_option maxHeartbeats 1150000 in
theorem relativeVelocityFrame_base_value (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (v : ComplexSections (Domain b punctured p s) AmbientModel) (x : CoordinateDomain punctured s) :
    (relativeVelocityFrame b punctured p s hp v).1.val.val x =
      simplePoleBaseCoefficient p (x.val none, fun j => x.val (some j))
        (v.val (relativeConeVelocityPoint b punctured p s hp x)) := by
  let f := normalizedVelocity b punctured p s hp v (normalBase p)
  change (orientedConeFrame punctured p s hp (-2) f).val.val x = _
  unfold orientedConeFrame
  rw [AddEquiv.trans_apply]
  change (((relativeConeFrameEquiv (fibreIndices (Fin 5)) (punctures punctured s) (some p)
    (pivot_mem_fibres p) (pivot_mem_punctures punctured hp) (-2)).symm
    ((orientHolomorphicFunction _ p) f)).val.val x) = _
  rw [relativeConeFrameEquiv_symm_apply]
  change x.val (some p) ^ (-2 : ℤ) * (((-1 : ℂ) ^ p.val) *
    ((normalizedToModel p).symm (v.val (relativeConeVelocityPoint b punctured p s hp x))) (normalBase p)) = _
  rw [velocityNormalizedToModel_base, zpow_neg, simplePoleBaseCoefficient]
  change (x.val (some p) ^ (2 : ℕ))⁻¹ * _ =
    (-1 : ℂ) ^ p.val * (x.val (some p))⁻¹ ^ (2 : ℕ) * _
  rw [inv_pow]
  ring

set_option maxHeartbeats 1150000 in
theorem relativeVelocityFrame_fibre_value (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (v : ComplexSections (Domain b punctured p s) AmbientModel) (q : NormalizedIndex p) (x : CoordinateDomain punctured s) :
    ((relativeVelocityFrame b punctured p s hp v).2 q).val.val x =
      simplePoleFibreCoefficient p (x.val none, fun j => x.val (some j))
        (v.val (relativeConeVelocityPoint b punctured p s hp x)) q.val := by
  let f := normalizedVelocity b punctured p s hp v (normalFibre p q)
  change (orientedConeFrame punctured p s hp (-1) f).val.val x = _
  unfold orientedConeFrame
  rw [AddEquiv.trans_apply]
  change (((relativeConeFrameEquiv (fibreIndices (Fin 5)) (punctures punctured s) (some p)
    (pivot_mem_fibres p) (pivot_mem_punctures punctured hp) (-1)).symm
    ((orientHolomorphicFunction _ p) f)).val.val x) = _
  rw [relativeConeFrameEquiv_symm_apply]
  change x.val (some p) ^ (-1 : ℤ) * (((-1 : ℂ) ^ p.val) *
    ((normalizedToModel p).symm (v.val (relativeConeVelocityPoint b punctured p s hp x))) (normalFibre p q)) = _
  rw [velocityNormalizedToModel_fibre, zpow_neg, zpow_one]
  change (x.val (some p))⁻¹ * _ = (((-1 : ℂ) ^ p.val) * (x.val (some p))⁻¹) * _
  ring

#print axioms relativeVelocityFrame
#print axioms relativeVelocityFrame_base_value
#print axioms relativeVelocityFrame_fibre_value

end

end MumfordUpstream.CubicAnalyticRelativeVelocityFrames

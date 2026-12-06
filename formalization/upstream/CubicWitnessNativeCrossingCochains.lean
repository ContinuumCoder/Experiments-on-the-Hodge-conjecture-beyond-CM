import MumfordUpstream.AlgebraicAffineLogComplementRealization
import MumfordUpstream.SmoothLocalizationEvaluation
import MumfordUpstream.CubicWitnessAffineCrossingCharts

/-! The actual smooth evaluation on the punctured pointed Newton
charts, applied to the degree-four and degree-five log cochains. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace MvPolynomial
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

private abbrev V := Fin 5 → ℂ

/-- The actual smooth domain of a pointed affine Newton chart. -/
def newtonPivotBasicOpen (f : ChartPolynomials) : Opens V where
  carrier := {x | eval x f ≠ 0}
  is_open' := isOpen_ne_fun
    (by
      have h := smoothPolynomialEvaluation_contMDiff (⊤ : Opens V) f
      let j : V → ↥(⊤ : Opens V) := fun x => ⟨x,trivial⟩
      have hj : Continuous j := continuous_id.subtype_mk _
      have hc := h.continuous.comp hj
      convert hc using 1
      funext x
      exact (smoothPolynomialEvaluation_apply (⊤ : Opens V) f (j x)).symm)
    continuous_const

def newtonPivotEvaluation (f : ChartPolynomials) :
    Localization.Away f →ₐ[ℂ] C(↥(newtonPivotBasicOpen f),ℂ) :=
  smoothAwayEvaluation f (smoothPolynomialEvaluation (newtonPivotBasicOpen f))
    (fun x => by rw [smoothPolynomialEvaluation_apply]; exact x.property)

theorem newtonPivotEvaluation_contMDiff (f : ChartPolynomials) (a : Localization.Away f) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (newtonPivotEvaluation f a) :=
  smoothAwayEvaluation_contMDiff f (smoothPolynomialEvaluation (newtonPivotBasicOpen f))
    (smoothPolynomialEvaluation_contMDiff _) _ a

@[simp] theorem newtonPivotEvaluation_algebraMap (f P : ChartPolynomials)
    (x : newtonPivotBasicOpen f) :
    newtonPivotEvaluation f (algebraMap ChartPolynomials (Localization.Away f) P) x = eval x.val P := by
  rw [newtonPivotEvaluation, smoothAwayEvaluation_algebraMap, smoothPolynomialEvaluation_apply]

section Secondary

variable (p : ChartPolynomials) (f : Localization.Away p)

/-- The second basic open of the étale pivot lies inside the first
derivation neighborhood. -/
def newtonSecondaryBasicOpen : Opens (newtonPivotBasicOpen p) where
  carrier := {x | newtonPivotEvaluation p f x ≠ 0}
  is_open' := isOpen_ne_fun (newtonPivotEvaluation p f).continuous continuous_const

private def restrictedSecondaryEvaluation :
    Localization.Away p →ₐ[ℂ] C(↥(newtonSecondaryBasicOpen p f),ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ ⟨Subtype.val,continuous_subtype_val⟩).comp
    (newtonPivotEvaluation p)

private theorem restrictedSecondaryEvaluation_contMDiff (a : Localization.Away p) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (restrictedSecondaryEvaluation p f a) := by
  change ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞
    ((newtonPivotEvaluation p a : newtonPivotBasicOpen p → ℂ) ∘ Subtype.val)
  exact (newtonPivotEvaluation_contMDiff p a).comp contMDiff_subtype_val

def newtonSecondaryEvaluation : Localization.Away f →ₐ[ℂ] C(↥(newtonSecondaryBasicOpen p f),ℂ) :=
  smoothAwayEvaluation f (restrictedSecondaryEvaluation p f) (fun x => x.property)

theorem newtonSecondaryEvaluation_contMDiff (a : Localization.Away f) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (newtonSecondaryEvaluation p f a) :=
  smoothAwayEvaluation_contMDiff f (restrictedSecondaryEvaluation p f)
    (restrictedSecondaryEvaluation_contMDiff p f) _ a

end Secondary

/-- An algebraic point of the two successive étale localizations
lies in the corresponding genuine analytic coordinate open. -/
theorem newtonSecondaryBasicOpen_contains_of_point (y : V) (p : ChartPolynomials)
    (f : Localization.Away p) (η : Localization.Away f →+* (chartPointIdeal y).ResidueField)
    (hη : ∀ a : ChartPolynomials,
      η (algebraMap ChartPolynomials (Localization.Away f) a) =
        algebraMap ChartPolynomials (chartPointIdeal y).ResidueField a) :
    ∃ x : newtonSecondaryBasicOpen p f, x.val.val = y := by
  let R := Localization.Away p
  let B := Localization.Away f
  let j : R →+* B := algebraMap R B
  have hp' : η (j (algebraMap ChartPolynomials R p)) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := R) p).map (η.comp j)).ne_zero
  have hP : eval y p ≠ 0 := by
    intro h
    apply hp'
    change η (algebraMap R B (algebraMap ChartPolynomials R p)) = 0
    rw [← IsScalarTower.algebraMap_apply ChartPolynomials R B, hη]
    exact Ideal.algebraMap_residueField_eq_zero.mpr (RingHom.mem_ker.mpr h)
  let x : newtonPivotBasicOpen p := ⟨y,hP⟩
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj p f
  have hEval : newtonPivotEvaluation p f x * (eval y p)^n = eval y a := by
    have hv := congrArg (fun r : R => newtonPivotEvaluation p r x) ha
    simpa only [map_mul, map_pow, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      newtonPivotEvaluation_algebraMap] using hv
  have hf' : η (j f) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := B) f).map η).ne_zero
  have hNE : η (j (algebraMap ChartPolynomials R a)) ≠ 0 := by
    have he := congrArg (fun r : R => η (j r)) ha
    simp only [map_mul,map_pow] at he
    rw [← he]
    exact mul_ne_zero hf' (pow_ne_zero n hp')
  have hf : newtonPivotEvaluation p f x ≠ 0 := by
    intro hz
    apply hNE
    have hzero : eval y a = 0 := by simpa only [hz,zero_mul] using hEval.symm
    change η (algebraMap R B (algebraMap ChartPolynomials R a)) = 0
    rw [← IsScalarTower.algebraMap_apply ChartPolynomials R B, hη]
    exact Ideal.algebraMap_residueField_eq_zero.mpr (RingHom.mem_ker.mpr hzero)
  exact ⟨⟨x,hf⟩,rfl⟩

/-- The canonical smooth realization applies on a neighborhood of
the original point of each actual affine crossing model. -/
theorem etaleBoundaryCoordinates_smoothNewtonChart (y : V) (P : ChartPolynomials)
    (E : Finset ↥(Mumford.Cubic.Toric.vanishingCoordinates y)) (h : EtaleBoundaryCoordinates y P) :
    ∃ (i : Fin 5)
      (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
      (n : ℕ)
      (c : AffineCrossingData (Localization.Away f) (BoundaryChartIndices y n))
      (x : newtonSecondaryBasicOpen (pderiv i P) f),
      x.val.val = y ∧ c.g = algebraMap ChartPolynomials (Localization.Away f) P ∧
        c.t = pointBoundaryEquation (Localization.Away f) y E ∧ c.normalIndex = Sum.inr none := by
  obtain ⟨i,_,f,n,c,η,hg,ht,hn,hη⟩ := etaleBoundaryCoordinates_affineCrossingData_contains y P E h
  obtain ⟨x,hx⟩ := newtonSecondaryBasicOpen_contains_of_point y (pderiv i P) f η hη
  exact ⟨i,f,n,c,x,hx,hg,ht,hn⟩

#print axioms newtonSecondaryBasicOpen_contains_of_point
#print axioms etaleBoundaryCoordinates_smoothNewtonChart

section Crossing

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (p : ChartPolynomials) (f : Localization.Away p) (c : AffineCrossingData (Localization.Away f) ι)

/-- Delete both the actual strict and exceptional factors of the
pointed Newton chart. -/
def newtonCrossingPuncturedOpen : Opens (newtonSecondaryBasicOpen p f) where
  carrier := {x | newtonSecondaryEvaluation p f (c.g*c.t) x ≠ 0}
  is_open' := isOpen_ne_fun (newtonSecondaryEvaluation p f (c.g*c.t)).continuous continuous_const

private def restrictedPivotEvaluation :
    Localization.Away f →ₐ[ℂ] C(↥(newtonCrossingPuncturedOpen p f c),ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ ⟨Subtype.val,continuous_subtype_val⟩).comp
    (newtonSecondaryEvaluation p f)

omit [LinearOrder ι] in
private theorem restrictedPivotEvaluation_contMDiff (a : Localization.Away f) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (restrictedPivotEvaluation p f c a) := by
  change ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞
    ((newtonSecondaryEvaluation p f a : newtonSecondaryBasicOpen p f → ℂ) ∘ Subtype.val)
  exact (newtonSecondaryEvaluation_contMDiff p f a).comp contMDiff_subtype_val

/-- Evaluation of the localized coordinate ring on the actual
punctured Newton open, with no choice of an analytic realization. -/
def newtonCrossingEvaluation : c.crossingOpenRing →ₐ[ℂ] C(↥(newtonCrossingPuncturedOpen p f c),ℂ) :=
  smoothAwayEvaluation (c.g*c.t) (restrictedPivotEvaluation p f c) (fun x => x.property)

omit [LinearOrder ι] in
theorem newtonCrossingEvaluation_contMDiff (a : c.crossingOpenRing) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (newtonCrossingEvaluation p f c a) :=
  smoothAwayEvaluation_contMDiff (c.g*c.t) (restrictedPivotEvaluation p f c)
    (restrictedPivotEvaluation_contMDiff p f c) _ a

/-- The actual algebraic crossing complex realizes on the actual
punctured smooth domain of this Newton chart. -/
def newtonCrossingRealization : c.affineCrossingComplex ⟶
    ManifoldDeRham.manifoldDeRhamComplex V (newtonCrossingPuncturedOpen p f c) :=
  c.affineCrossingToSmoothComplement (newtonCrossingEvaluation p f c)
    (newtonCrossingEvaluation_contMDiff p f c)

/-- The degree-four correction and its degree-five derivative use
the same native differential after evaluation, without extension
by a selected representative. -/
theorem newtonCrossingRealization_differential_four :
    (newtonCrossingRealization p f c).f 4 ≫
        (ManifoldDeRham.manifoldDeRhamComplex V (newtonCrossingPuncturedOpen p f c)).d 4 5 =
      ModuleCat.ofHom (c.affineCrossingDifferential 4) ≫ (newtonCrossingRealization p f c).f 5 := by
  have h := (newtonCrossingRealization p f c).comm 4 5
  have hd : c.affineCrossingComplex.d 4 5 = ModuleCat.ofHom (c.affineCrossingDifferential 4) :=
    CochainComplex.of_d (fun q => ModuleCat.of ℂ (c.crossingKernel q))
      (fun q => ModuleCat.ofHom (c.affineCrossingDifferential q)) 4
  rw [hd] at h
  exact h

#print axioms newtonPivotEvaluation_algebraMap
#print axioms newtonCrossingEvaluation_contMDiff
#print axioms newtonCrossingRealization_differential_four

end Crossing
end
end MumfordUpstream.CubicAmbientTopology

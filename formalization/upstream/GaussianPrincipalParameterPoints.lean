import MumfordUpstream.GaussianSmoothParameterFamily
import MumfordUpstream.GaussianParameterUnitBoundary
import MumfordUpstream.FinitePunctureCoordinates

/-! The ordinary complex points of the principal parameter open use exactly
the original finite coordinate with finitely many deleted values. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial Set Topology
open OAI.PiExponent
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev A (g : ℂ[X]) := affineSchemeOver ℂ (Localization.Away g)

def gaussianPrincipalParameterOpenOver (g : ℂ[X]) : A g ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Algebra.algHom ℂ ℂ[X] (Localization.Away g)) ≫
    finiteParameterChartOver

instance (g : ℂ[X]) : IsOpenImmersion (gaussianPrincipalParameterOpenOver g).left :=
  inferInstanceAs (IsOpenImmersion (gaussianPrincipalParameterOpen g))

private def polynomialCharacterHomeomorph : ℂ ≃ₜ affineComplexPoints ℂ[X] where
  toEquiv :=
    ⟨Polynomial.aeval, fun χ => χ Polynomial.X, Polynomial.aeval_X,
      fun χ => Polynomial.algHom_ext (Polynomial.aeval_X (χ Polynomial.X))⟩
  continuous_toFun := by
    apply (affineComplexPoints.continuous_iff _).mpr
    intro f
    change Continuous (fun z : ℂ => Polynomial.aeval z f)
    have h (z : ℂ) : Polynomial.aeval z f = f.eval z := by
      rw [Polynomial.aeval_def]
      exact Polynomial.eval₂_id
    simpa only [h] using f.continuous
  continuous_invFun := (affineComplexPoints.continuous_iff _).mp continuous_id Polynomial.X

private theorem polynomialCharacter_eval (g : ℂ[X]) (z : ℂ) :
    polynomialCharacterHomeomorph z g = g.eval z := by
  change Polynomial.aeval z g = _
  rw [Polynomial.aeval_def]
  exact Polynomial.eval₂_id

/-- The parameter localization has exactly the expected punctured-plane
topology, in the coordinate (c) of the original quotient. -/
def gaussianPrincipalParameterHomeomorph (g : ℂ[X]) :
    schemeComplexPoints (A g) ≃ₜ {z : ℂ // g.eval z ≠ 0} :=
  (affineSchemePointHomeomorph (Localization.Away g)).symm.trans
    ((affineComplexPoints.localizationPointHomeomorph g).trans
      (polynomialCharacterHomeomorph.subtype (fun z => by
        change g.eval z ≠ 0 ↔ polynomialCharacterHomeomorph z g ≠ 0
        rw [polynomialCharacter_eval])).symm)

/-- The homeomorphism commutes pointwise with the map to the projective
parameter line. -/
theorem gaussianPrincipalParameterHomeomorph_over (g : ℂ[X])
    (t : schemeComplexPoints (A g)) :
    schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g) t =
      finiteParameterPoint (gaussianPrincipalParameterHomeomorph g t).1 := by
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv (Localization.Away g)).surjective t
  change affineSchemePointEquiv _ χ ≫ (_ ≫ finiteParameterChartOver) = _
  rw [← Category.assoc, ← affineSchemePointEquiv_comap]
  unfold finiteParameterPoint
  change affineSchemePointEquiv ℂ[X] (χ.comp (Algebra.algHom ℂ ℂ[X] _)) ≫ finiteParameterChartOver =
    affineSchemePointEquiv ℂ[X] (Polynomial.aeval _) ≫ finiteParameterChartOver
  congr 2
  change _ = polynomialCharacterHomeomorph
    (polynomialCharacterHomeomorph.symm
      ((affineComplexPoints.localizationPointHomeomorph g)
        ((affineSchemePointHomeomorph (Localization.Away g)).symm
          ((affineSchemePointHomeomorph (Localization.Away g)) χ))).val)
  rw [Homeomorph.symm_apply_apply]
  exact (polynomialCharacterHomeomorph.apply_symm_apply
    (χ.comp (Algebra.algHom ℂ ℂ[X] _))).symm

theorem gaussianPrincipalParameterOpenOver_pointRange (g : ℂ[X]) :
    Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g)) =
      finiteParameterPoint '' {z : ℂ | g.eval z ≠ 0} := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(gaussianPrincipalParameterHomeomorph g t).2,
      (gaussianPrincipalParameterHomeomorph_over g t).symm⟩
  · rintro ⟨z,hz,rfl⟩
    let t := (gaussianPrincipalParameterHomeomorph g).symm ⟨z,hz⟩
    refine ⟨t,(gaussianPrincipalParameterHomeomorph_over g t).trans ?_⟩
    rw [(gaussianPrincipalParameterHomeomorph g).apply_symm_apply]

theorem finite_gaussianPrincipalParameterExcluded (g : ℂ[X]) (hg : g ≠ 0) :
    {z : ℂ | g.eval z = 0}.Finite := by
  convert Polynomial.rootSet_finite (p := g) ℂ using 1
  ext z
  change g.eval z = 0 ↔ z ∈ g.rootSet ℂ
  rw [Polynomial.mem_rootSet]
  change g.eval z = 0 ↔ g ≠ 0 ∧ polynomialCharacterHomeomorph z g = 0
  rw [polynomialCharacter_eval]
  exact (and_iff_right hg).symm

theorem gaussianPrincipalParameterOpenOver_avoids_zero_infinity (g : ℂ[X])
    (hg : Polynomial.X ∣ g) (t : schemeComplexPoints (A g)) :
    schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g) t ≠ finiteParameterPoint 0 ∧
      schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g) t ≠ reciprocalParameterPoint 0 := by
  rw [gaussianPrincipalParameterHomeomorph_over]
  let z := gaussianPrincipalParameterHomeomorph g t
  refine ⟨fun h => z.2 ?_,nativeFiniteParameterPoint_ne_infinity _⟩
  obtain ⟨q,rfl⟩ := hg
  rw [nativeFiniteParameterPoint_injective h, eval_mul, eval_X, zero_mul]

/-- The original algebraic parameter open has the separated-coordinate
punctured-plane model used in the affine Leray calculation. -/
theorem exists_gaussianPrincipalParameterPuncturedPlane (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ P : Mumford.AffinePunctureCover.Punctures {z : ℂ // g.eval z = 0},
      Nonempty (schemeComplexPoints (A g) ≃ₜ Mumford.AffinePunctureCover.puncturedPlane P) := by
  let Z := {z : ℂ | g.eval z = 0}
  let : Finite Z := finite_gaussianPrincipalParameterExcluded g hg
  obtain ⟨P,⟨e⟩⟩ := Mumford.AffinePunctureCover.exists_puncturedPlaneHomeomorph
    (Subtype.val : Z → ℂ) Subtype.val_injective
  have hZ : ({z : ℂ | g.eval z ≠ 0} : Set ℂ) = (Set.range (Subtype.val : Z → ℂ))ᶜ := by
    rw [Subtype.range_coe]
    rfl
  exact ⟨P,⟨(gaussianPrincipalParameterHomeomorph g).trans ((Homeomorph.setCongr hZ).trans e)⟩⟩

/-- The actual open subset of the compact parameter space, used for
both the native parabolic Leray map and the affine calculation. -/
def gaussianPrincipalAnalyticParameter (g : ℂ[X]) :
    TopologicalSpace.Opens (schemeComplexPoints compactPeriodParameterLine) :=
  ⟨_, (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion
    (gaussianPrincipalParameterOpenOver g)).isOpen_range⟩

theorem exists_gaussianPrincipalAnalyticPuncturedPlane (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ P : Mumford.AffinePunctureCover.Punctures {z : ℂ // g.eval z = 0},
      Nonempty (gaussianPrincipalAnalyticParameter g ≃ₜ Mumford.AffinePunctureCover.puncturedPlane P) := by
  obtain ⟨P,⟨e⟩⟩ := exists_gaussianPrincipalParameterPuncturedPlane g hg
  let k := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (gaussianPrincipalParameterOpenOver g)
  exact ⟨P,⟨k.isEmbedding.toHomeomorph.symm.trans e⟩⟩

theorem nativeParameterPoint_finite_or_infinity (x : schemeComplexPoints compactPeriodParameterLine) :
    x = reciprocalParameterPoint 0 ∨ ∃ z : ℂ, finiteParameterPoint z = x := by
  let a (i : Bool) : affineSchemeOver ℂ ℂ[X] ⟶ compactPeriodParameterLine :=
    Over.homMk (ProjectiveLine.chartMap ℂ i) (ProjectiveLine.chartMap_structureMap ℂ i)
  have h : schemeComplexPoints.underlying x ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  let : IsOpenImmersion (a i).left := ProjectiveLine.chartMap_isOpenImmersion ℂ i
  have hx : x ∈ Set.range (schemeComplexPoints.map (a i)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact hi
  obtain ⟨u,rfl⟩ := hx
  let χ := (affineSchemePointEquiv ℂ[X]).symm u
  let z := polynomialCharacterHomeomorph.symm χ
  have hχ : affineSchemePointEquiv ℂ[X] (Polynomial.aeval z) = u := by
    change affineSchemePointEquiv ℂ[X] (polynomialCharacterHomeomorph
      (polynomialCharacterHomeomorph.symm χ)) = u
    rw [Homeomorph.apply_symm_apply]
    exact (affineSchemePointEquiv ℂ[X]).apply_symm_apply _
  rw [← hχ]
  cases i
  · exact Or.inr ⟨z,rfl⟩
  · change reciprocalParameterPoint z = _ ∨ ∃ w, finiteParameterPoint w = reciprocalParameterPoint z
    by_cases hz : z = 0
    · exact Or.inl (congrArg reciprocalParameterPoint hz)
    · exact Or.inr ⟨z⁻¹,finiteParameterPoint_inv_eq_reciprocal z hz⟩

/-- Finitely many points are removed from the actual compact parameter
line by a nonempty principal open. -/
theorem gaussianPrincipalAnalyticParameter_complement_finite (g : ℂ[X]) (hg : g ≠ 0) :
    ((gaussianPrincipalAnalyticParameter g : Set (schemeComplexPoints compactPeriodParameterLine))ᶜ).Finite := by
  let Z := {z : ℂ | g.eval z = 0}
  have hZ : Z.Finite := finite_gaussianPrincipalParameterExcluded g hg
  apply ((Set.finite_singleton (reciprocalParameterPoint 0)).union (hZ.image finiteParameterPoint)).subset
  intro x hx
  rcases nativeParameterPoint_finite_or_infinity x with e | ⟨z,rfl⟩
  · exact Or.inl e
  · refine Or.inr ⟨z,?_,rfl⟩
    by_contra hz
    apply hx
    change finiteParameterPoint z ∈ Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g))
    rw [gaussianPrincipalParameterOpenOver_pointRange]
    exact ⟨z,hz,rfl⟩

#print axioms gaussianPrincipalParameterHomeomorph_over
#print axioms gaussianPrincipalParameterOpenOver_pointRange
#print axioms finite_gaussianPrincipalParameterExcluded
#print axioms gaussianPrincipalParameterOpenOver_avoids_zero_infinity
#print axioms exists_gaussianPrincipalParameterPuncturedPlane
#print axioms exists_gaussianPrincipalAnalyticPuncturedPlane
#print axioms gaussianPrincipalAnalyticParameter_complement_finite

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

import MumfordUpstream.GaussianCompactMarkedAnalyticPatch
import MumfordUpstream.CubicMovingRegularScheme
import MumfordUpstream.CubicInfinityMarkedRegular
import MumfordUpstream.CubicAmbientAffinePatchComparison

/-! The original marked chart of a fixed Gaussian fibre lands in the
smooth locus of its actual compact cubic. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Set
open CubicCompactAffineChart CubicCompactPivotChart CubicRelativePurity CubicAmbientTopology
open CubicAlgebraicDivisorGlobal CubicProjectiveTopology
open CubicAlgebraicAmbient CubicAlgebraicBaseProjection
open OAI.PiExponent.ProjectiveLine (structureMap)
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable (p : IncidenceIndex → ℂ) (t : ℂ)

private abbrev q : CubicPlaneParameter := ((branchPlaneRows p).entries,t)
private abbrev A := cubicCoefficientsAt p t
private abbrev M := markedCompactAffineChart p t
private abbrev B := CompactAffineRing (A p t)
private abbrev S := AlgebraicCubicChartRing p
private abbrev R := MarkedAlgebraicCubicChartRing p
private abbrev MOver := Over.mk
  (pullback.snd _ _ ≫ fixedCubicAffineStructure p t : M p t ⟶ Spec (.of ℂ))
private abbrev a : MOver p t ⟶ affineSchemeOver ℂ (B p t) := Over.homMk (pullback.snd _ _) rfl

private def s : affineSchemeOver ℂ (B p t) ⟶ affineSchemeOver ℂ (S p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (cubicChartSpecialization p t)

private def m : MOver p t ⟶ affineSchemeOver ℂ (R p) :=
  Over.homMk (pullback.fst _ _) (by
    change pullback.fst _ _ ≫ _ = pullback.snd _ _ ≫ _
    rw [← (markedAlgebraicCubicChartOpen p).w, ← Category.assoc, pullback.condition, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (s p t).w)

private theorem marked_square : m p t ≫ markedAlgebraicCubicChartOpen p = a p t ≫ s p t := by
  apply Over.OverMorphism.ext
  exact pullback.condition

def markedCompactCubicOver : MOver p t ⟶ cubicFamilyAlgebraicOver (A p t) :=
  Over.homMk (markedCompactChartInclusion p t) (by
    change (pullback.snd _ _ ≫ compactCubicAffineOpen (A p t)) ≫ _ = _
    have h : (cubicFamilyAlgebraicOver (A p t)).hom =
        cubicDivisorProjection (A p t) ≫ structureMap ℂ := (Category.assoc _ _ _).symm
    rw [Category.assoc,h]
    exact congrArg (pullback.snd _ _ ≫ ·) (compactCubicAffineOpenAt_over (A p t) true))

private abbrev j := markedCompactCubicOver

instance : IsOpenImmersion (j p t).left :=
  inferInstanceAs (IsOpenImmersion (markedCompactChartInclusion p t))

private abbrev χB (z : schemeComplexPoints (MOver p t)) :=
  (affineSchemePointHomeomorph (B p t)).symm (z ≫ a p t)

private abbrev χR (z : schemeComplexPoints (MOver p t)) :=
  (affineSchemePointHomeomorph (R p)).symm (z ≫ m p t)

private theorem χ_comap_eq (z : schemeComplexPoints (MOver p t)) :
    (χR p t z).comp (Algebra.algHom ℂ (S p) (R p)) = (χB p t z).comp (cubicChartSpecialization p t) := by
  apply (affineSchemePointEquiv (S p)).injective
  change affineSchemePointEquiv (S p) (affineComplexPoints.comap _ _) =
    affineSchemePointEquiv (S p) (affineComplexPoints.comap _ _)
  rw [affineSchemePointEquiv_comap, affineSchemePointEquiv_comap]
  have hR : affineSchemePointEquiv (R p) (χR p t z) = z ≫ m p t :=
    (affineSchemePointHomeomorph (R p)).apply_symm_apply _
  have hB : affineSchemePointEquiv (B p t) (χB p t z) = z ≫ a p t :=
    (affineSchemePointHomeomorph (B p t)).apply_symm_apply _
  rw [hR,hB,Category.assoc,Category.assoc]
  exact congrArg (z ≫ ·) (marked_square p t)

private abbrev d (z : schemeComplexPoints (MOver p t)) : FibreChartPolynomial →ₐ[ℂ] ℂ :=
  (χB p t z).comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {compactAffineEquation (A p t)}))

private def v (z : schemeComplexPoints (MOver p t)) (i : Fin 5) : ℂ :=
  if h : i = 0 then d p t z (MvPolynomial.C Polynomial.X)
  else d p t z (MvPolynomial.X ⟨i,h⟩)

abbrev markedCompactCubicCoordinates (z : schemeComplexPoints (MOver p t)) : Fin 5 → ℂ := v p t z

def markedCompactCubicToVariable : MOver p t ⟶ affineSchemeOver ℂ (S p) := a p t ≫ s p t

theorem markedCompactCubicCoordinate_character (z : schemeComplexPoints (MOver p t)) (i : Fin 5) :
    (affineSchemePointHomeomorph (S p)).symm (z ≫ markedCompactCubicToVariable p t)
      (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc)) = markedCompactCubicCoordinates p t z i := by
  let h := affineSchemePointHomeomorph (S p)
  have hE : h.symm (z ≫ markedCompactCubicToVariable p t) =
      (χB p t z).comp (cubicChartSpecialization p t) := by
    apply h.injective
    rw [h.apply_symm_apply]
    change z ≫ (a p t ≫ s p t) = affineSchemePointEquiv (S p)
      (affineComplexPoints.comap (cubicChartSpecialization p t) (χB p t z))
    rw [affineSchemePointEquiv_comap, show affineSchemePointEquiv (B p t) (χB p t z) = z ≫ a p t
      from (affineSchemePointHomeomorph (B p t)).apply_symm_apply _, Category.assoc]
    rfl
  change h.symm (z ≫ markedCompactCubicToVariable p t) _ = _
  rw [hE]
  change χB p t z (cubicChartSpecialization p t (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))) = _
  rw [cubicChartSpecialization_coordinate]
  by_cases hi : i = 0
  · simp only [markedCompactCubicCoordinates, v, dite_eq_left hi]
    rfl
  · simp only [markedCompactCubicCoordinates, v, dite_eq_right hi]
    rfl

private theorem second_ne_zero (hp : Function.Injective p) (z : schemeComplexPoints (MOver p t)) :
    v p t z 1 ≠ 0 := by
  have hn := markedCubicCharacter_second_ne_zero p hp (χR p t z)
  change ((χR p t z).comp (Algebra.algHom ℂ (S p) (R p))) (Ideal.Quotient.mk _ (MvPolynomial.X 1)) ≠ 0 at hn
  rw [χ_comap_eq] at hn
  change χB p t z (cubicChartSpecialization p t (Ideal.Quotient.mk _ (MvPolynomial.X 1))) ≠ 0 at hn
  rw [cubicChartSpecialization_second] at hn
  exact hn

private abbrev patch (z : schemeComplexPoints (MOver p t)) := witnessToFinitePatch (v p t z)

private theorem point_ambient (z : schemeComplexPoints (MOver p t)) :
    ((z ≫ j p t) ≫ cubicFamilyAlgebraicInclusion (A p t)).left =
      (compactAmbientPointHomeomorph (projectivePatchMap true 0 (patch p t z))).left := by
  have hB : affineSchemePointEquiv (B p t) (χB p t z) = z ≫ a p t :=
    (affineSchemePointHomeomorph (B p t)).apply_symm_apply _
  rw [compactAmbientPointHomeomorph_pivot]
  have hChart : ambientPivotChart true (0 : Fin 5) = compactCubicAmbientOpenAt true := rfl
  rw [hChart]
  simp only [Over.comp_left, j, markedCompactCubicOver, cubicFamilyAlgebraicInclusion, Over.homMk_left, markedCompactChartInclusion,
    Category.assoc, compactCubicAffineOpenAt_toAmbient]
  have hQ : (affineSchemePointEquiv FibreChartPolynomial (d p t z)).left =
      (z ≫ a p t).left ≫ (compactCubicAffineToAmbient (A p t) true).left := by
    change (affineSchemePointEquiv FibreChartPolynomial (affineComplexPoints.comap _ _)).left = _
    rw [affineSchemePointEquiv_comap, hB, Over.comp_left]
    rfl
  rw [← Category.assoc]
  change ((z ≫ a p t).left ≫ (compactCubicAffineToAmbient (A p t) true).left) ≫
    compactCubicAmbientOpenAt true = _
  rw [← hQ]
  apply congrArg (· ≫ compactCubicAmbientOpenAt true)
  change Spec.map (CommRingCat.ofHom (d p t z).toRingHom) = _
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_ofHom]
  apply MvPolynomial.ringHom_ext
  · intro g
    have hh : ∀ u : ℂ, d p t z (MvPolynomial.C (Polynomial.C u)) = u :=
      fun u => (d p t z).commutes u
    simp only [RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
    change d p t z (MvPolynomial.C g) = Polynomial.eval (v p t z 0) g
    have h := Polynomial.ringHom_ext (f := (d p t z).toRingHom.comp MvPolynomial.C)
      (g := Polynomial.evalRingHom (v p t z 0)) (by intro u; simpa using hh u)
      (by simp [v])
    exact DFunLike.congr_fun h g
  · rintro ⟨i,hi⟩
    simp only [RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval_X]
    change d p t z (MvPolynomial.X ⟨i,hi⟩) = patch p t z _
    fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem markedCompactCubicPoint_ambient (z : schemeComplexPoints (MOver p t)) :
    (z ≫ markedCompactCubicOver p t) ≫ cubicFamilyAlgebraicInclusion (A p t) =
      compactAmbientPointHomeomorph (projectivePatchMap true 0 (witnessToFinitePatch (markedCompactCubicCoordinates p t z))) :=
  Over.OverMorphism.ext (point_ambient p t z)

private theorem markedPoint_regular (hp : Function.Injective p) (z : schemeComplexPoints (MOver p t)) :
    (movingCubicPointHomeomorph (A p t)).symm (z ≫ j p t) ∈ cubicFamilyOpen (q p t) := by
  let w := (movingCubicPointHomeomorph (A p t)).symm (z ≫ j p t)
  have h := movingCubicPointHomeomorph_inclusion (A p t) w
  have hE : movingCubicPointHomeomorph (A p t) w = z ≫ j p t :=
    (movingCubicPointHomeomorph (A p t)).apply_symm_apply _
  rw [hE] at h
  have hv : w.val = projectivePatchMap true 0 (patch p t z) := by
    apply compactAmbientPointHomeomorph.injective
    apply Over.OverMorphism.ext
    rw [← h]
    exact point_ambient p t z
  have hz : projectivePatchMap true 0 (patch p t z) ∈ cubicAnalyticLocus (A p t) := by
    rw [← hv]
    exact w.property
  have hs : (fibreNormalized 0 (patch p t z)).val 1 = v p t z 1 := rfl
  have hZ := infinityMarkedPoint_mem_cubicFamilyOpen (q p t) _ _ (hs.symm ▸ second_ne_zero p t hp z) hz
  have hEq : w = (⟨projectivePatchMap true 0 (patch p t z),hz⟩ : CubicFamilyFibre (q p t)) := Subtype.ext hv
  change w ∈ cubicFamilyOpen (q p t)
  rwa [hEq]

variable (hp : Function.Injective p)
variable (hJ : cubicProjectiveJacobianLocus (coefficients (q p t).rows (q p t).2) =
  range (movingSectionAmbientPoint (q p t).rows (q p t).2))

include hp in
private theorem markedCompactCubic_range :
    range (j p t).left ⊆ range (movingCubicRegularInclusion (q p t) hJ).left := by
  intro u hu
  change u ∈ range (movingCubicRegularOpen (q p t) hJ).ι
  rw [← Scheme.Hom.coe_opensRange, (movingCubicRegularOpen (q p t) hJ).opensRange_ι]
  change u ∉ movingCubicDeletedPoints (q p t) hJ
  rintro ⟨i,hi⟩
  let w := cubicFamilySingularFibrePoint (q p t) hJ i
  let y := movingCubicPointHomeomorph (A p t) w
  have hy : y ∈ range (schemeComplexPoints.map (j p t)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    change y.underlying = u at hi
    change y.underlying ∈ range (j p t).left
    rwa [hi]
  obtain ⟨z,hz⟩ := hy
  have hq : (movingCubicPointHomeomorph (A p t)).symm (z ≫ j p t) = w := by
    change z ≫ j p t = y at hz
    rw [hz]
    exact (movingCubicPointHomeomorph (A p t)).symm_apply_apply w
  have hr := markedPoint_regular p t hp z
  rw [hq] at hr
  exact hr ⟨i,rfl⟩

/-- The marked open immersion factors through the actual algebraic smooth
open used for the interior-cohomology comparison. -/
def markedCompactCubicToRegular : MOver p t ⟶ movingCubicRegularOver (q p t) hJ := by
  let k := movingCubicRegularInclusion (q p t) hJ
  refine Over.homMk (IsOpenImmersion.lift k.left (j p t).left (markedCompactCubic_range p t hp hJ)) ?_
  rw [← k.w, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact (j p t).w

theorem markedCompactCubicToRegular_comp :
    markedCompactCubicToRegular p t hp hJ ≫ movingCubicRegularInclusion (q p t) hJ = j p t := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion (markedCompactCubicToRegular p t hp hJ).left := by
  let k := movingCubicRegularInclusion (q p t) hJ
  let f := markedCompactCubicToRegular p t hp hJ
  have hk : f.left ≫ k.left = (j p t).left := congrArg Over.Hom.left (markedCompactCubicToRegular_comp p t hp hJ)
  let : IsOpenImmersion (f.left ≫ k.left) := hk.symm ▸ inferInstanceAs (IsOpenImmersion (j p t).left)
  exact IsOpenImmersion.of_comp f.left k.left

#print axioms second_ne_zero
#print axioms point_ambient
#print axioms markedCompactCubicCoordinate_character
#print axioms markedPoint_regular
#print axioms markedCompactCubicToRegular_comp

end
end MumfordUpstream.GaussianCompactCubicChart

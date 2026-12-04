import Mumford.CubicProjectiveCharts
import Mumford.CubicLocalJets
import Mumford.DeligneIntersectionComplex

/-!
# The analytic topology of the witness chart `e = 1`

The affine hypersurface is the zero set of the scaled witness equation in
`ℂ⁵`, with its subspace topology. Its Jacobian locus has the two points
computed in the manuscript. The open complement is equivariant for the
covering involution and gives the input to the native Deligne complex.
-/

namespace Mumford.Cubic

open CategoryTheory TopologicalSpace MvPolynomial

noncomputable section

/-- Complex coordinates `(h,b,f,X,z)` in the chart `e=1`. -/
abbrev WitnessAffineCoordinates := Fin 5 → ℂ

def witnessAffineEquation (a : WitnessAffineCoordinates) : ℂ :=
  scaledCubicEquation (a 0) 1 (a 1) (a 2) (a 3) (a 4)

abbrev witnessAffinePolynomial : MvPolynomial (Fin 5) ℂ := localChartEquation0 ℂ

theorem witnessAffinePolynomial_eval (a : WitnessAffineCoordinates) :
    MvPolynomial.eval a witnessAffinePolynomial = witnessAffineEquation a := by
  simp [localChartEquation0, witnessAffineEquation, scaledCubicEquation, map_ofNat]

theorem continuous_witnessAffineEquation : Continuous witnessAffineEquation := by
  unfold witnessAffineEquation scaledCubicEquation
  fun_prop

abbrev WitnessAffine := {a : WitnessAffineCoordinates // witnessAffineEquation a = 0}

theorem witnessAffine_isClosed : IsClosed {a : WitnessAffineCoordinates | witnessAffineEquation a = 0} :=
  isClosed_eq continuous_witnessAffineEquation continuous_const

abbrev witnessAffineSpace : TopCat.{0} := TopCat.of WitnessAffine

def witnessAffinePartial (j : Fin 5) (a : WitnessAffineCoordinates) : ℂ :=
  MvPolynomial.eval a (MvPolynomial.pderiv j witnessAffinePolynomial)

private def toProjectiveCoordinates (a : WitnessAffineCoordinates) : Fin 6 → ℂ :=
  ![a 0, 1, a 1, a 2, a 3, a 4]

private def toProjectiveIndex : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]

private theorem witnessAffinePartial_eq_projective (i : Fin 5) (a : WitnessAffineCoordinates) :
    witnessAffinePartial i a = finitePartialDerivative (toProjectiveIndex i) (toProjectiveCoordinates a) := by
  fin_cases i <;> simp [witnessAffinePartial, localChartEquation0, finitePartialDerivative,
    toProjectiveCoordinates, toProjectiveIndex, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]

/-- Euler's identity in the projective fibre coordinates, evaluated at `e=1`. -/
private theorem witnessAffine_euler (a : WitnessAffineCoordinates) :
    finitePartialDerivative 1 (toProjectiveCoordinates a) +
        a 1 * witnessAffinePartial 1 a + a 2 * witnessAffinePartial 2 a +
        a 3 * witnessAffinePartial 3 a + a 4 * witnessAffinePartial 4 a =
      3 * witnessAffineEquation a := by
  simp [witnessAffinePartial_eq_projective, toProjectiveCoordinates, toProjectiveIndex,
    finitePartialDerivative, witnessAffineEquation, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]
  ring

private theorem affineJacobian_iff_projective (a : WitnessAffineCoordinates) :
    (witnessAffineEquation a = 0 ∧ ∀ i, witnessAffinePartial i a = 0) ↔
      FiniteJacobianVanishing (toProjectiveCoordinates a) := by
  constructor
  · rintro ⟨ha, hd⟩
    have hb (i : Fin 5) : finitePartialDerivative (toProjectiveIndex i) (toProjectiveCoordinates a) = 0 :=
      (witnessAffinePartial_eq_projective i a).symm.trans (hd i)
    have he : finitePartialDerivative 1 (toProjectiveCoordinates a) = 0 := by
      simpa only [ha, hd, mul_zero, add_zero] using witnessAffine_euler a
    refine ⟨ha, ?_⟩
    intro j
    fin_cases j
    · exact hb 0
    · exact he
    · exact hb 1
    · exact hb 2
    · exact hb 3
    · exact hb 4
  · intro h
    exact ⟨h.1, fun i => (witnessAffinePartial_eq_projective i a).trans (h.2 _)⟩

def witnessPoint0Coordinates : WitnessAffineCoordinates := ![0, 0, 0, 0, 0]
def witnessPoint1Coordinates : WitnessAffineCoordinates := ![-5, 0, -1, 1, 0]

theorem witnessAffineJacobian_iff (a : WitnessAffineCoordinates) :
    (witnessAffineEquation a = 0 ∧ ∀ i, witnessAffinePartial i a = 0) ↔
      a = witnessPoint0Coordinates ∨ a = witnessPoint1Coordinates := by
  rw [affineJacobian_iff_projective, toProjectiveCoordinates]
  have hproj : (![1, a 1, a 2, a 3, a 4] : Fin 5 → ℂ) ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    simp at h₀
  rw [finiteJacobian_projective_iff _ _ _ _ _ _ hproj]
  constructor
  · rintro (⟨_, h0, h1, h2, h3, h4⟩ | ⟨_, h0, h1, h2, h3, h4⟩)
    · exact Or.inl (by funext j; fin_cases j <;> simp [witnessPoint0Coordinates, h0, h1, h2, h3, h4])
    · exact Or.inr (by funext j; fin_cases j <;> simp [witnessPoint1Coordinates, h0, h1, h2, h3, h4])
  · rintro (rfl | rfl)
    · simp [witnessPoint0Coordinates]
    · simp [witnessPoint1Coordinates]

def witnessAffinePoint0 : WitnessAffine :=
  ⟨witnessPoint0Coordinates, ((witnessAffineJacobian_iff _).mpr (Or.inl rfl)).1⟩

def witnessAffinePoint1 : WitnessAffine :=
  ⟨witnessPoint1Coordinates, ((witnessAffineJacobian_iff _).mpr (Or.inr rfl)).1⟩

theorem witnessAffinePoints_ne : witnessAffinePoint0 ≠ witnessAffinePoint1 := by
  intro h
  have h₀ := congrArg (fun x : WitnessAffine => x.val 0) h
  norm_num [witnessAffinePoint0, witnessAffinePoint1, witnessPoint0Coordinates, witnessPoint1Coordinates] at h₀

def witnessAffineSingularPoints : Set WitnessAffine := {witnessAffinePoint0, witnessAffinePoint1}

theorem mem_witnessAffineSingularPoints (a : WitnessAffine) :
    a ∈ witnessAffineSingularPoints ↔ ∀ j, witnessAffinePartial j a.val = 0 := by
  have h := witnessAffineJacobian_iff a.val
  simp only [a.property, true_and] at h
  rw [h]
  simp only [witnessAffineSingularPoints, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, witnessAffinePoint0, witnessAffinePoint1]

def witnessAffineRegularOpen : Opens witnessAffineSpace :=
  ⟨witnessAffineSingularPointsᶜ, by
    have h : witnessAffineSingularPoints.Finite := (Set.finite_singleton _).insert _
    exact h.isClosed.isOpen_compl⟩

theorem mem_witnessAffineRegularOpen (a : WitnessAffine) :
    a ∈ witnessAffineRegularOpen ↔ ∃ j, witnessAffinePartial j a.val ≠ 0 := by
  change a ∉ witnessAffineSingularPoints ↔ _
  rw [mem_witnessAffineSingularPoints, not_forall]

def witnessAffineRegularInclusion : (Opens.toTopCat witnessAffineSpace).obj witnessAffineRegularOpen ⟶
    witnessAffineSpace :=
  witnessAffineRegularOpen.inclusion'

theorem witnessAffineRegularInclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding witnessAffineRegularInclusion :=
  witnessAffineRegularOpen.isOpenEmbedding

private def negateCoveringCoordinate (a : WitnessAffineCoordinates) : WitnessAffineCoordinates :=
  ![a 0, a 1, a 2, a 3, -a 4]

private theorem negateCoveringCoordinate_involutive : Function.Involutive negateCoveringCoordinate := by
  intro a
  funext j
  fin_cases j <;> simp [negateCoveringCoordinate]

private theorem continuous_negateCoveringCoordinate : Continuous negateCoveringCoordinate := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [negateCoveringCoordinate] <;> fun_prop

private def ambientCoveringInvolution : WitnessAffineCoordinates ≃ₜ WitnessAffineCoordinates where
  toFun := negateCoveringCoordinate
  invFun := negateCoveringCoordinate
  left_inv := negateCoveringCoordinate_involutive
  right_inv := negateCoveringCoordinate_involutive
  continuous_toFun := continuous_negateCoveringCoordinate
  continuous_invFun := continuous_negateCoveringCoordinate

private theorem witnessAffineEquation_neg (a : WitnessAffineCoordinates) :
    witnessAffineEquation (negateCoveringCoordinate a) = witnessAffineEquation a := by
  simp [witnessAffineEquation, negateCoveringCoordinate, scaledCubicEquation]

/-- On the actual affine hypersurface, the covering involution changes the sign of `z`. -/
def witnessAffineInvolution : WitnessAffine ≃ₜ WitnessAffine :=
  ambientCoveringInvolution.subtype fun a => by
    change witnessAffineEquation a = 0 ↔ witnessAffineEquation (negateCoveringCoordinate a) = 0
    rw [witnessAffineEquation_neg]

theorem witnessAffineInvolution_apply (a : WitnessAffine) :
    (witnessAffineInvolution a).val = ![a.val 0, a.val 1, a.val 2, a.val 3, -a.val 4] := rfl

theorem witnessAffineInvolution_involutive : Function.Involutive witnessAffineInvolution :=
  fun a => Subtype.ext (negateCoveringCoordinate_involutive a.val)

theorem witnessAffineInvolution_point0 : witnessAffineInvolution witnessAffinePoint0 = witnessAffinePoint0 := by
  apply Subtype.ext
  rw [witnessAffineInvolution_apply]
  simp [witnessAffinePoint0, witnessPoint0Coordinates]

theorem witnessAffineInvolution_point1 : witnessAffineInvolution witnessAffinePoint1 = witnessAffinePoint1 := by
  apply Subtype.ext
  rw [witnessAffineInvolution_apply]
  simp [witnessAffinePoint1, witnessPoint1Coordinates]

def witnessAffineRegularInvolution : witnessAffineRegularOpen ≃ₜ witnessAffineRegularOpen :=
  witnessAffineInvolution.subtype fun a => by
    change a ∉ witnessAffineSingularPoints ↔ witnessAffineInvolution a ∉ witnessAffineSingularPoints
    have h0 : witnessAffineInvolution a = witnessAffinePoint0 ↔ a = witnessAffinePoint0 := by
      calc
        _ ↔ witnessAffineInvolution a = witnessAffineInvolution witnessAffinePoint0 := by
          rw [witnessAffineInvolution_point0]
        _ ↔ _ := witnessAffineInvolution.injective.eq_iff
    have h1 : witnessAffineInvolution a = witnessAffinePoint1 ↔ a = witnessAffinePoint1 := by
      calc
        _ ↔ witnessAffineInvolution a = witnessAffineInvolution witnessAffinePoint1 := by
          rw [witnessAffineInvolution_point1]
        _ ↔ _ := witnessAffineInvolution.injective.eq_iff
    simp only [witnessAffineSingularPoints, Set.mem_insert_iff, Set.mem_singleton_iff, h0, h1]

theorem witnessAffineRegularInvolution_involutive : Function.Involutive witnessAffineRegularInvolution :=
  fun a => Subtype.ext (witnessAffineInvolution_involutive a.val)

theorem witnessAffineRegularInclusion_equivariant :
    (TopCat.isoOfHomeo witnessAffineRegularInvolution).hom ≫ witnessAffineRegularInclusion =
      witnessAffineRegularInclusion ≫ (TopCat.isoOfHomeo witnessAffineInvolution).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro a
  rfl

/-- The unshifted native Deligne complex on the affine witness chart. -/
def witnessAffineDeligneComplex := DeligneIntersectionComplex.deligneComplex
  witnessAffineRegularInclusion witnessAffineRegularInclusion_isOpenEmbedding 4

/-- Unshifted rational intersection cohomology of the affine witness chart. -/
def witnessAffineIntersectionCohomology (n : ℤ) : ModuleCat.{0} ℚ :=
  DeligneIntersectionComplex.rationalIntersectionCohomology
    witnessAffineRegularInclusion witnessAffineRegularInclusion_isOpenEmbedding 4 n

end

end Mumford.Cubic

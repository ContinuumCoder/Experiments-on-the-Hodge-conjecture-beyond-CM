import MumfordUpstream.CubicCertifiedOpenPathRatios
import MumfordUpstream.CyclicPeriodCompactPaths

/-! The six periods on the certified slice come from closed words on
the actual complex-point open of the projective normalization. -/

namespace Mumford.CyclicPeriodField

noncomputable section

variable {b : CoverType} {p : Mumford.Cubic.IncidenceIndex → ℂ}

/-- The integral of the first eigenform along a directed path word. -/
def CoverPeriodWord.integralOne {x y : unbranchedCover b p} : CoverPeriodWord x y → ℂ
  | .nil _ => 0
  | .segment P => P.integral (fun _ => 1)
  | .append P Q => P.integralOne + Q.integralOne
  | .reverse P => -P.integralOne

theorem GeometricCoverPeriodChain.exists_word_integralOne {x y : unbranchedCover b p} {a : ℂ}
    (h : GeometricCoverPeriodChain (fun _ => 1) x y a) :
    ∃ W : CoverPeriodWord x y, W.integralOne = a := by
  induction h with
  | refl x => exact ⟨.nil x, rfl⟩
  | path P => exact ⟨.segment P, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨W, hW⟩ := ih₁
    obtain ⟨V, hV⟩ := ih₂
    exact ⟨.append W V, congrArg₂ (· + ·) hW hV⟩

end

end Mumford.CyclicPeriodField

namespace MumfordUpstream.CubicAmbientTopology

open Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField

noncomputable section

/-- Every point of a nonempty open set of ratios is realized by six
actual closed words in a common certified family member. Each word has
the rational compact singular class defined in `CyclicPeriodCompactPaths`. -/
theorem exists_certified_open_ratios_from_compactPathWords (b : CoverType) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) (U : Set (Fin 5 → ℂ)),
      IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e : Fin 5 → ℂ,
        let t := fixedBranchSlice a lambdaValue (x + e)
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∃ W : Fin 6 → ClosedPeriodWord b t.points,
          (W 0).2.integralOne ≠ 0 ∧
          normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => (W i).2.integralOne) 0 = y := by
  obtain ⟨a, lambdaValue, x, W, K, δ, u, hK, hAvoid, hSupport, hδ, hu, hOne, hRoot, hGeom, hFirst,
    U, hOpen, hCenter, hImage⟩ := exists_certified_fixedBranchSlice_open_path_ratios b
  refine ⟨a, lambdaValue, x, U, hOpen, ⟨_, hCenter⟩, ?_⟩
  intro y hy
  obtain ⟨e, he, hRatios, hNonzero, hInj, hCert, hJac⟩ := hImage y hy
  refine ⟨e, hInj, hCert, hJac, ?_⟩
  let t := fixedBranchSlice a lambdaValue (x + e)
  let F := fun e i => (W i).2.transportedPeriod (fun z t => u (z,t)) e
  have hlift (i : Fin 6) : ∃ V : ClosedPeriodWord b t.points, V.2.integralOne = F e i := by
    obtain ⟨z, hz⟩ := hGeom e he i
    obtain ⟨V, hV⟩ := hz.exists_word_integralOne
    exact ⟨⟨z,V⟩, hV⟩
  choose V hV using hlift
  refine ⟨V, by rw [hV]; exact hNonzero, ?_⟩
  funext i
  exact (by simpa only [normalizedPeriodRatios, hV] using congrFun hRatios i)

#print axioms exists_certified_open_ratios_from_compactPathWords

end

end MumfordUpstream.CubicAmbientTopology

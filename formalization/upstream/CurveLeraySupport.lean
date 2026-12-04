import MumfordUpstream.GeometricConiveau

/-! # Support from the three corrections on an affine base curve

This is the subspace argument in the support-transfer lemma of §2.4.
The invariant-cycle correction eliminates fiber restriction. Curve and
divisor corrections then eliminate the Tate quotient and the remaining
Leray class. The three lifting statements are explicit hypotheses for
the corresponding geometric and mixed-Hodge comparisons.
-/

namespace Mumford.Betti

open Mumford.Coniveau

noncomputable section

variable {F L T : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup L] [Module ℚ L]
  [AddCommGroup T] [Module ℚ T]

/-- The four compact corrections generate the image of the odd classes
in any target subspace containing their images. -/
theorem support_of_curve_leray_corrections {X P : Variety}
    (φ : X.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5)
    (odd : Submodule ℚ (X.rationalCohomology 5))
    (target : Submodule ℚ (P.rationalCohomology 5))
    (fiber : odd →ₗ[ℚ] F) (invariantCycles : Submodule ℚ odd)
    (liftFiber : LinearMap.range fiber ≤ invariantCycles.map fiber)
    (restrict : fiber.ker →ₗ[ℚ] L) (tate : L →ₗ[ℚ] T)
    (curveCycles divisorCycles : Submodule ℚ fiber.ker)
    (liftTate : LinearMap.range (tate.comp restrict) ≤ curveCycles.map (tate.comp restrict))
    (liftKernel : tate.ker ⊓ LinearMap.range restrict ≤ divisorCycles.map restrict)
    (supportInvariant : ∀ x ∈ invariantCycles, φ (x : X.rationalCohomology 5) ∈ target)
    (supportCurve : ∀ x ∈ curveCycles, φ ((x : odd) : X.rationalCohomology 5) ∈ target)
    (supportDivisor : ∀ x ∈ divisorCycles, φ ((x : odd) : X.rationalCohomology 5) ∈ target)
    (supportBoundary : ∀ x ∈ restrict.ker, φ ((x : odd) : X.rationalCohomology 5) ∈ target) :
    odd.map φ ≤ target := by
  rintro _ ⟨x, hx, rfl⟩
  let u : odd := ⟨x, hx⟩
  obtain ⟨v, hv, hvf⟩ := Submodule.mem_map.mp (liftFiber (LinearMap.mem_range_self fiber u))
  have hU : u - v ∈ fiber.ker := by
    rw [LinearMap.mem_ker, map_sub, hvf, sub_self]
  let u₀ : fiber.ker := ⟨u - v, hU⟩
  obtain ⟨c, hc, hct⟩ := Submodule.mem_map.mp (liftTate (LinearMap.mem_range_self (tate.comp restrict) u₀))
  have hL : restrict (u₀ - c) ∈ tate.ker ⊓ LinearMap.range restrict := by
    refine ⟨?_, LinearMap.mem_range_self restrict _⟩
    apply LinearMap.mem_ker.mpr
    rw [← LinearMap.comp_apply, map_sub, hct, sub_self]
  obtain ⟨d, hd, hdr⟩ := Submodule.mem_map.mp (liftKernel hL)
  have hD : u₀ - c - d ∈ restrict.ker := by
    rw [LinearMap.mem_ker, map_sub, hdr, sub_self]
  have h := target.add_mem
    (target.add_mem (target.add_mem (supportBoundary _ hD) (supportDivisor _ hd)) (supportCurve _ hc))
    (supportInvariant _ hv)
  simpa only [← map_add, ← Submodule.coe_add, sub_add_cancel, u₀, Submodule.coe_mk, u] using h

/-- The support-transfer lemma with target the second coniveau step. -/
theorem coniveau_of_curve_leray_corrections {X P : Variety}
    (φ : X.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5)
    (odd : Submodule ℚ (X.rationalCohomology 5))
    (fiber : odd →ₗ[ℚ] F) (invariantCycles : Submodule ℚ odd)
    (liftFiber : LinearMap.range fiber ≤ invariantCycles.map fiber)
    (restrict : fiber.ker →ₗ[ℚ] L) (tate : L →ₗ[ℚ] T)
    (curveCycles divisorCycles : Submodule ℚ fiber.ker)
    (liftTate : LinearMap.range (tate.comp restrict) ≤ curveCycles.map (tate.comp restrict))
    (liftKernel : tate.ker ⊓ LinearMap.range restrict ≤ divisorCycles.map restrict)
    (supportInvariant : ∀ x ∈ invariantCycles, φ (x : X.rationalCohomology 5) ∈ geometricConiveau P 2 5)
    (supportCurve : ∀ x ∈ curveCycles, φ ((x : odd) : X.rationalCohomology 5) ∈ geometricConiveau P 2 5)
    (supportDivisor : ∀ x ∈ divisorCycles, φ ((x : odd) : X.rationalCohomology 5) ∈ geometricConiveau P 2 5)
    (supportBoundary : ∀ x ∈ restrict.ker, φ ((x : odd) : X.rationalCohomology 5) ∈ geometricConiveau P 2 5) :
    odd.map φ ≤ geometricConiveau P 2 5 :=
  support_of_curve_leray_corrections φ odd _ fiber invariantCycles liftFiber restrict tate
    curveCycles divisorCycles liftTate liftKernel supportInvariant supportCurve supportDivisor supportBoundary

#print axioms support_of_curve_leray_corrections
#print axioms coniveau_of_curve_leray_corrections

end

end Mumford.Betti

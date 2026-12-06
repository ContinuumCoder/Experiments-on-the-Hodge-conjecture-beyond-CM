import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A parametrized smooth hypersurface agrees near its center with
the zero locus of any regular normal equation. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function Set Filter
open scoped ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem exists_local_image_eq_regularZero (f : E → ℂ) (g : F → E) (y : F)
    (hf : AnalyticAt ℂ f (g y)) (hg : AnalyticAt ℂ g y)
    (hVan : ∀ᶠ z in 𝓝 y, f (g z) = 0)
    (hRank : Module.finrank ℂ F + 1 = Module.finrank ℂ E)
    (hInj : Injective (fderiv ℂ g y)) (hSurj : Surjective (fderiv ℂ f (g y)))
    (V₀ : Set F) (hV₀ : V₀ ∈ 𝓝 y) :
    ∃ V ⊆ V₀, V ∈ 𝓝 y ∧ ∀ᶠ z in 𝓝 (g y), z ∈ g '' V ↔ f z = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℂ F
  let x := g y
  let D := fderiv ℂ f x
  let L := fderiv ℂ g y
  have hDL : D.comp L = 0 := by
    rw [← fderiv_comp y hf.differentiableAt hg.differentiableAt]
    change (f ∘ g) =ᶠ[𝓝 y] (fun _ => 0 : F → ℂ) at hVan
    rw [hVan.fderiv_eq, fderiv_fun_const]
    rfl
  have hKer : L.range = D.ker := by
    have hLe : L.range ≤ D.ker := by
      rintro z ⟨w,rfl⟩
      exact (DFunLike.congr_fun hDL w : D (L w) = 0)
    have hNum := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_self] at hNum
    have hL : Module.finrank ℂ L.range = Module.finrank ℂ F := LinearMap.finrank_range_of_inj hInj
    exact Submodule.eq_of_le_of_finrank_eq hLe (by
      change 1 + Module.finrank ℂ D.ker = Module.finrank ℂ E at hNum
      omega)
  obtain ⟨p,hP⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  let P := p.toContinuousLinearMap
  have hPL (z : F) : P (L z) = z := DFunLike.congr_fun hP z
  let T := P.prod D
  have hT : Injective T := by
    intro v w h
    have h0 : T (v-w) = 0 := by rw [map_sub,h,sub_self]
    have hd : v-w ∈ D.ker := congrArg Prod.snd h0
    rw [← hKer] at hd
    obtain ⟨u,hu⟩ := hd
    have hp : P (v-w) = 0 := congrArg Prod.fst h0
    rw [← hu] at hp
    change P (L u) = 0 at hp
    rw [hPL] at hp
    rw [hp,map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  have hDims : Module.finrank ℂ E = Module.finrank ℂ (F × ℂ) := by
    rw [Module.finrank_prod,Module.finrank_self,hRank]
  let C := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hT,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDims).mp hT⟩).toContinuousLinearEquiv
  let k (z : E) := (P z,f z)
  have hkA : AnalyticAt ℂ k x := (P.analyticAt x).prod hf
  have hkD : HasFDerivAt k C.toContinuousLinearMap x := P.hasFDerivAt.prodMk hf.differentiableAt.hasFDerivAt
  let hω : ContDiffAt ℂ ω k x := hkA.contDiffAt
  have hω₀ : (ω : ℕ∞ω) ≠ 0 := by decide
  let A := hω.toOpenPartialHomeomorph k hkD hω₀
  have hxA : x ∈ A.source := hω.mem_toOpenPartialHomeomorph_source hkD hω₀
  let l := P ∘ g
  have hlA : AnalyticAt ℂ l y := (P.analyticAt (x := g y)).comp hg
  have hlD : HasFDerivAt l (ContinuousLinearEquiv.refl ℂ F).toContinuousLinearMap y := by
    have hd := P.hasFDerivAt.comp y hg.differentiableAt.hasFDerivAt
    have he : P.comp L = (ContinuousLinearEquiv.refl ℂ F).toContinuousLinearMap :=
      ContinuousLinearMap.ext hPL
    exact hd.congr_fderiv he
  let hLocal : ContDiffAt ℂ ω l y := hlA.contDiffAt
  let B := hLocal.toOpenPartialHomeomorph l hlD hω₀
  have hyB : y ∈ B.source := hLocal.mem_toOpenPartialHomeomorph_source hlD hω₀
  let V := (B.source ∩ g ⁻¹' A.source ∩ (f ∘ g) ⁻¹' {0}) ∩ V₀
  have hV : V ∈ 𝓝 y := inter_mem
    (inter_mem (inter_mem (B.open_source.mem_nhds hyB) (hg.continuousAt (A.open_source.mem_nhds hxA))) hVan) hV₀
  have hy₀ : P x ∈ B.target := B.map_source hyB
  have hBY : B.symm (P x) = y := B.left_inv hyB
  have hCont : ContinuousAt (B.symm ∘ P) x :=
    (B.symm.continuousAt hy₀).comp P.continuous.continuousAt
  have hBV : ∀ᶠ z in 𝓝 x, B.symm (P z) ∈ V := hCont (by simpa only [comp_apply,hBY] using hV)
  have hBT : ∀ᶠ z in 𝓝 x, P z ∈ B.target := P.continuous.continuousAt (B.open_target.mem_nhds hy₀)
  refine ⟨V,inter_subset_right,hV,?_⟩
  filter_upwards [A.open_source.mem_nhds hxA,hBV,hBT] with z hz hVz hTz
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.1.2
  · intro hZ
    let u := B.symm (P z)
    have hu₀ : P (g u) = P z := B.right_inv hTz
    have hu₁ : f (g u) = 0 := hVz.1.2
    have hAeq : A (g u) = A z := Prod.ext hu₀ (hu₁.trans hZ.symm)
    exact ⟨u,hVz,A.injOn hVz.1.1.2 hz hAeq⟩

#print axioms exists_local_image_eq_regularZero

end
end MumfordUpstream.RelativeBoundaryCoordinates

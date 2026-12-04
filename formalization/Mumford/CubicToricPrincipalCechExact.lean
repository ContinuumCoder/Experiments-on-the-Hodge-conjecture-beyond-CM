import Mumford.CubicToricLinearCech
import Mumford.CubicToricZeroPoleH1

/-! Localizing the genuine Newton coefficient complex at an
arbitrary principal function of the base preserves both checked
cohomology vanishings. -/

namespace Mumford.Cubic.Toric

open CategoryTheory
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option maxHeartbeats 6100000

theorem nativeNewtonDelta_square (k : RayHeight.RayHeight) (n : ℕ)
    (c : NativeNewtonCochain k n) :
    abelianCechDelta _ _ (n+1) (abelianCechDelta _ _ n c) = 0 := by
  let F := RayHeight.coefficientPresheaf k
  let U := witnessNewtonMaximalOpens
  let C := (cechComplexFunctor U).obj F
  let x : C.X n := (abelianCechCoordinates F U n).symm c
  have hc : abelianCechCoordinates F U n x = c := (abelianCechCoordinates F U n).apply_symm_apply c
  rw [← hc,← abelianCechCoordinates_d,← abelianCechCoordinates_d]
  have h := ConcreteCategory.congr_hom (C.d_comp_d n (n+1) (n+2)) x
  change C.d (n+1) (n+2) (C.d n (n+1) x) = 0 at h
  rw [h,map_zero]

theorem linearNewtonCech_exact_of_native (k : RayHeight.RayHeight) (n : ℕ)
    (h : ∀ c : NativeNewtonCochain k (n+1), abelianCechDelta _ _ (n+1) c = 0 →
      ∃ b : NativeNewtonCochain k n, abelianCechDelta _ _ n b = c) :
    Function.Exact (linearNewtonDelta k n) (linearNewtonDelta k (n+1)) := by
  intro c
  obtain ⟨x,rfl⟩ := (nativeToLinearNewtonCochain_bijective k (n+1)).2 c
  constructor
  · intro hc
    have hx : abelianCechDelta _ _ (n+1) x = 0 := by
      apply (nativeToLinearNewtonCochain_bijective k (n+2)).1
      rw [nativeToLinearNewtonCochain_delta,map_zero]
      exact hc
    obtain ⟨b,hb⟩ := h x hx
    refine ⟨nativeToLinearNewtonCochain k n b,?_⟩
    rw [← nativeToLinearNewtonCochain_delta,hb]
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (nativeToLinearNewtonCochain_bijective k n).2 y
    rw [← hy,← nativeToLinearNewtonCochain_delta,← nativeToLinearNewtonCochain_delta,
      nativeNewtonDelta_square,map_zero]

theorem witnessZeroPole_linearNewtonCech_H1_localized (k : Fin 6) (r : NewtonAmbientRing) :
    Function.Exact
      (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta (zeroPoleHeight k) 0))
      (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta (zeroPoleHeight k) 1)) :=
  localization_of_linearNewtonCech_exact (zeroPoleHeight k) 0
    (linearNewtonCech_exact_of_native (zeroPoleHeight k) 0 (zeroPole_nativeCech_H1_exact k)) r

theorem witnessZeroPole_linearNewtonCech_H2_localized (k : Fin 6) (r : NewtonAmbientRing) :
    Function.Exact
      (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta (zeroPoleHeight k) 1))
      (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta (zeroPoleHeight k) 2)) :=
  localization_of_linearNewtonCech_exact (zeroPoleHeight k) 1
    (linearNewtonCech_exact_of_native (zeroPoleHeight k) 1 (zeroPole_nativeCech_H2_exact k)) r

#print axioms witnessZeroPole_linearNewtonCech_H1_localized
#print axioms witnessZeroPole_linearNewtonCech_H2_localized

end
end Mumford.Cubic.Toric

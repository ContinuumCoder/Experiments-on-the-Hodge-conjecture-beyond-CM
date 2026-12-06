import Mumford.CubicNativeLogToRelaxed

/-! A strict logarithmic form supplies its Laurent normal-obstruction
certificate after clearing the local and original equations. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Fintype ι] [LinearOrder ι]

theorem logNumeratorQuotient_mem_otherBoundary (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (hg : IsRegular g) (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (w : logNumeratorLattice (K := ℂ) q g) (hw : w.val ∈ logNumeratorLattice q t) :
    logNumeratorQuotient b q g hg w ∈ logNumeratorLattice (K := ℂ) (q+1) t := by
  apply (smul_mem_logNumeratorLattice_iff b (q+1) t g hg' _).mp
  rw [logNumeratorQuotient_spec]
  exact logNumeratorMap_mem_crossing q t g w.val hw

theorem strictLog_normalObstruction_commonNumerator (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ)
    (g : A) (hg : IsRegular g) (u : Bˣ) (m : B)
    (w : logNumeratorLattice (K := ℂ) q g) :
    let ω := u⁻¹.val • coefficientExteriorMap ℂ A B q w.val
    let ν := u⁻¹.val • coefficientExteriorMap ℂ A B (q+1) (logNumeratorQuotient b q g hg w)
    let F := m * algebraMap A B g
    logNumeratorMap q F (m • ω) = F • (m • ν + logNumeratorMap q m ω) := by
  intro ω ν F
  let gB := algebraMap A B g
  have hNat := LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q g) w.val
  change coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q g w.val) =
    logNumeratorMap q gB (coefficientExteriorMap ℂ A B q w.val) at hNat
  have h : logNumeratorMap q gB ω = gB • ν := by
    change logNumeratorMap q gB (u⁻¹.val • coefficientExteriorMap ℂ A B q w.val) =
      gB • (u⁻¹.val • coefficientExteriorMap ℂ A B (q+1) (logNumeratorQuotient b q g hg w))
    rw [map_smul (logNumeratorMap (K := ℂ) q gB),← hNat,← logNumeratorQuotient_spec b q g hg w,
      map_smul]
    rw [← algebraMap_smul B g,smul_comm u⁻¹.val gB]
  change logNumeratorMap q (m*gB) (m • ω) = (m*gB) • (m • ν + logNumeratorMap q m ω)
  rw [logNumeratorMap_mul,map_smul (logNumeratorMap (K := ℂ) q gB),
    map_smul (logNumeratorMap (K := ℂ) q m),h]
  simp only [smul_add,smul_smul]
  have h1 : m * (m * gB) = (m*gB) * m := by ring
  rw [h1,mul_comm gB m]

#print axioms logNumeratorQuotient_mem_otherBoundary
#print axioms strictLog_normalObstruction_commonNumerator

end
end Mumford.Cubic

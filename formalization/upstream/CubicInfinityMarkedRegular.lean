import MumfordUpstream.CubicSectionIncidence
import MumfordUpstream.CubicFamilyDeligne

/-! On the cubic's marked infinity chart the second homogeneous fibre
coordinate is a unit, so this chart avoids both singular sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Mumford.Cubic Mumford.CubicPlaneConfiguration CubicProjectiveTopology

noncomputable section

theorem infinityAmbientInclusion_ne_movingSection_of_second_ne_zero
    (P : PlaneRows ℂ) (lambdaValue k : ℂ) (v : FibreNonzero) (hb : v.val 1 ≠ 0) (j : Fin 2) :
    infinityAmbientInclusion (k, Projectivization.mk' ℂ v) ≠ movingSectionAmbientPoint P lambdaValue j := by
  intro h
  rw [movingSectionAmbientPoint_eq_chartInclusion] at h
  obtain ⟨hk,hv⟩ := (infinityAmbientInclusion_eq_section_iff _ k j v).mp h
  have hn : sectionBase (framedSecondSectionRoot P lambdaValue) j ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hk
    exact zero_ne_one hk
  have h1 := hv 1
  have hz : (fibreChange (sectionBase (framedSecondSectionRoot P lambdaValue) j) (sectionFibre j).val) 1 = 0 := by
    fin_cases j <;> rfl
  rw [hz,mul_zero] at h1
  exact (mul_ne_zero hn hb) h1

theorem infinityMarkedPoint_mem_cubicFamilyOpen
    (q : CubicPlaneParameter) (k : ℂ) (v : FibreNonzero) (hb : v.val 1 ≠ 0)
    (h : infinityAmbientInclusion (k, Projectivization.mk' ℂ v) ∈
      cubicAnalyticLocus (coefficients q.rows q.2)) :
    (⟨infinityAmbientInclusion (k, Projectivization.mk' ℂ v),h⟩ : CubicFamilyFibre q) ∈ cubicFamilyOpen q := by
  rintro ⟨j,hj⟩
  exact infinityAmbientInclusion_ne_movingSection_of_second_ne_zero q.rows q.2 k v hb j hj.symm

#print axioms infinityMarkedPoint_mem_cubicFamilyOpen

end
end MumfordUpstream.CubicAmbientTopology

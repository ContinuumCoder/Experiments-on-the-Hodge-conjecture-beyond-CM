import Mumford.CubicBasisNormalPivot
import Mumford.CubicHypersurfaceTangentBasis
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! An adapted Kähler frame on a principal Zariski open can be found
from any pointed étale frame of a smooth principal divisor. -/

namespace Mumford.Cubic

open KaehlerDifferential Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Fintype ι]

theorem hypersurfaceNormalPivot_notMem_of_etaleFrame (b : Basis ι A Ω[A⁄K])
    (d : Basis κ B Ω[B⁄K]) (j : κ) (g : A) (hd : D K B (algebraMap A B g) = d j)
    (q : Ideal B) (hq : q ≠ ⊤) : ∃ i : ι, b.coord i (D K A g) ∉ q.comap (algebraMap A B) := by
  classical
  by_contra! h
  let v := D K A g
  let L := KaehlerDifferential.map K K A B
  let x := d.coord j
  have hSum : ∑ i : ι, b.coord i v • b i = v := by
    simpa only [Basis.coord_apply] using b.sum_repr v
  have hMapped := congrArg (fun w => x (L w)) hSum
  have hM : L v = d j := (KaehlerDifferential.map_D K K A B g).trans hd
  rw [map_sum, map_sum, hM] at hMapped
  have hOne : x (d j) = 1 := by simp [x, Basis.coord_apply]
  rw [hOne] at hMapped
  apply hq (Ideal.eq_top_of_isUnit_mem _ (hMapped ▸ Ideal.sum_mem _ fun i _ => ?_) isUnit_one)
  rw [map_smul, ← algebraMap_smul B, map_smul, smul_eq_mul]
  exact q.mul_mem_right _ (h i)

/-- An invertible normal coordinate in an étale extension gives a basis
containing the normal derivative and a basis on the strict quotient. -/
theorem exists_hypersurfaceFrame_of_etaleUnitPivot [Algebra.FormallyEtale A B]
    (b : Basis ι A Ω[A⁄K]) (i : ι) (g : A) (hu : IsUnit (algebraMap A B (b.coord i (D K A g)))) :
    let g' := algebraMap A B g
    ∃ (d : Basis ι B Ω[B⁄K]),
      D K B g' = d i ∧ Nonempty (Basis (TangentVariables i) (hypersurfaceRing g') Ω[hypersurfaceRing g'⁄K]) := by
  classical
  let g' := algebraMap A B g
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale K A B
  let d := h.basis b
  let u := hu.unit
  have hCoord : d.coord i (D K B g') = (u : B) := by
    have hd : ∑ j : ι, b.coord j (D K A g) • b j = D K A g := by
      simpa only [Basis.coord_apply] using b.sum_repr (D K A g)
    have hE := congrArg (fun w => KaehlerDifferential.map K K A B w) hd
    have he : D K B g' = ∑ j : ι, algebraMap A B (b.coord j (D K A g)) • d j := by
      rw [map_sum, KaehlerDifferential.map_D] at hE
      rw [← hE]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, algebraMap_smul, h.basis_apply]
    have hi : d.coord i (d i) = 1 := by simp [Basis.coord_apply]
    have hz (j : ι) (hj : j ≠ i) : d.coord i (d j) = 0 := by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj)]
    rw [he, map_sum, Finset.sum_eq_single i, map_smul, hi, smul_eq_mul, mul_one]
    · exact hu.unit_spec.symm
    · intro j _ hj
      rw [map_smul, hz j hj, smul_zero]
    · simp
  let e := basisWithNormalPivot d i (D K B g') u hCoord
  have hNormal : D K B g' = e i := (basisWithNormalPivot_apply d i _ u hCoord).symm
  exact ⟨e, hNormal, ⟨hypersurfaceTangentBasis e i g' hNormal⟩⟩

/-- Inverting a normal coordinate produces a basis containing the
localized normal derivative and the resulting actual tangent basis. -/
theorem exists_localizedHypersurfaceFrame (b : Basis ι A Ω[A⁄K]) (i : ι) (g : A) :
    let a := b.coord i (D K A g)
    let C := Localization.Away a
    let g' := algebraMap A C g
    ∃ (d : Basis ι C Ω[C⁄K]),
      D K C g' = d i ∧ Nonempty (Basis (TangentVariables i) (hypersurfaceRing g') Ω[hypersurfaceRing g'⁄K]) := by
  let a := b.coord i (D K A g)
  let C := Localization.Away a
  let : Algebra.Etale A C := Algebra.Etale.of_isLocalizationAway a
  exact exists_hypersurfaceFrame_of_etaleUnitPivot (B := C) b i g (IsLocalization.Away.algebraMap_isUnit a (S := C))

#print axioms hypersurfaceNormalPivot_notMem_of_etaleFrame
#print axioms exists_hypersurfaceFrame_of_etaleUnitPivot
#print axioms exists_localizedHypersurfaceFrame

end
end Mumford.Cubic

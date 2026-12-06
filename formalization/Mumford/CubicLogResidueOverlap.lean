import Mumford.CubicLogResidueRestriction

/-! The residue on an overlap where both local divisor equations change. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- The closed overlap is the quotient by the restricted strict equation,
which may be presented by any unit multiple of that equation. -/
@[instance_reducible]
def hypersurfaceOverlapAlgebra (g : A) (u : Bˣ) :
    Algebra (hypersurfaceRing g) (hypersurfaceRing ((u : B) * algebraMap A B g)) := by
  apply Ideal.Quotient.algebraQuotientOfLEComap
  rw [Ideal.span_singleton_le_iff_mem]
  change algebraMap A B g ∈ Ideal.span {((u : B) * algebraMap A B g)}
  rw [Ideal.mem_span_singleton]
  exact ⟨(u⁻¹ : Bˣ), by rw [mul_comm (u : B), mul_assoc, Units.mul_inv, mul_one]⟩

theorem hypersurfaceOverlap_tower (g : A) (u : Bˣ) :
    letI := hypersurfaceOverlapAlgebra g u
    IsScalarTower K (hypersurfaceRing g) (hypersurfaceRing ((u : B) * algebraMap A B g)) := by
  let := hypersurfaceOverlapAlgebra g u
  apply IsScalarTower.of_algebraMap_eq
  intro z
  change Ideal.Quotient.mk _ (algebraMap K B z) = Ideal.Quotient.mk _ (algebraMap A B (algebraMap K A z))
  rw [← IsScalarTower.algebraMap_apply]

theorem hypersurfaceResidue_restrict_changeEquations
    (b : Basis ι A Ω[A⁄K]) (i : ι) (d : Basis κ B Ω[B⁄K]) (j : κ)
    (q : ℕ) (g : A) (u v : Bˣ) (hg : D K A g = b i)
    (hg' : D K B ((u : B) * algebraMap A B g) = d j)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    let C := hypersurfaceRing g
    let T := hypersurfaceRing ((u : B) * algebraMap A B g)
    letI := hypersurfaceOverlapAlgebra g u
    letI := hypersurfaceOverlap_tower (K := K) g u
    hypersurfaceResidue d j q ((u : B) * algebraMap A B g)
        (((v*u : Bˣ) : B) • coefficientExteriorMap K A B (q+1) w) =
      (v : B) • coefficientExteriorMap K C T q (hypersurfaceResidue b i q g w) := by
  let C := hypersurfaceRing g
  let T := hypersurfaceRing ((u : B) * algebraMap A B g)
  let : Algebra C T := hypersurfaceOverlapAlgebra g u
  let : IsScalarTower K C T := hypersurfaceOverlap_tower (K := K) g u
  let : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ζ := coefficientExteriorMap K A B (q+1) w
  obtain ⟨η, hη⟩ := residueRepresentative_exists b i q g hg w hw
  have h := logResidueRepresentative_restrict (B := B) q g w η hη
  have h' := (logResidueRepresentative_changeEquation q (algebraMap A B g) u ζ
    (coefficientExteriorMap K A B q η)).mpr h
  change hypersurfaceResidue d j q ((u : B) * algebraMap A B g) (((v*u : Bˣ) : B) • ζ) =
    (v : B) • coefficientExteriorMap K C T q (hypersurfaceResidue b i q g w)
  rw [Units.val_mul, mul_smul, map_smul,
    hypersurfaceResidue_of_representative d j q _ hg' _ _ h',
    hypersurfaceResidue_of_representative b i q g hg _ _ hη,
    coefficientExteriorMap_comp_apply (K := K) (B := C),
    coefficientExteriorMap_comp_apply (K := K) (B := B)]

#print axioms hypersurfaceResidue_restrict_changeEquations

end
end Mumford.Cubic

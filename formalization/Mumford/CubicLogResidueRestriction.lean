import Mumford.CubicLogNormalCrossingResidue
import Mumford.CubicEtaleLogNumeratorLift

/-! The normal residue commutes with actual affine restrictions and
with changing the equation of its principal divisor by a unit. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {K A B ι κ : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem logResidueRepresentative_restrict (q : ℕ) (g : A)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (η : ⋀[A]^q Ω[A⁄K])
    (h : logResidueRepresentative q g w η) :
    logResidueRepresentative q (algebraMap A B g)
      (coefficientExteriorMap K A B (q+1) w) (coefficientExteriorMap K A B q η) := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨coefficientExteriorMap K A B (q+1) z,?_⟩
  rw [map_add,map_smul,← algebraMap_smul B]
  congr 1
  exact LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := K) (B := B) q g) η

theorem hypersurfaceResidue_restrict
    (b : Basis ι A Ω[A⁄K]) (i : ι) (b' : Basis κ B Ω[B⁄K]) (i' : κ)
    (q : ℕ) (g : A) (hg : D K A g = b i) (hg' : D K B (algebraMap A B g) = b' i')
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    letI := hypersurfaceQuotientAlgebra (A := B) g
    letI := hypersurfaceQuotient_tower (K := K) (A := B) g
    coefficientExteriorMap K (hypersurfaceRing g) (hypersurfaceRing (algebraMap A B g)) q
        (hypersurfaceResidue b i q g w) =
      hypersurfaceResidue b' i' q (algebraMap A B g) (coefficientExteriorMap K A B (q+1) w) := by
  let C := hypersurfaceRing g
  let T := hypersurfaceRing (algebraMap A B g)
  letI : Algebra C T := hypersurfaceQuotientAlgebra (A := B) g
  letI : IsScalarTower K C T := hypersurfaceQuotient_tower (K := K) (A := B) g
  letI : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hg w hw
  have hRep := logResidueRepresentative_restrict (B := B) q g w η hη
  change coefficientExteriorMap K C T q (hypersurfaceResidue b i q g w) =
    hypersurfaceResidue b' i' q (algebraMap A B g) (coefficientExteriorMap K A B (q+1) w)
  rw [hypersurfaceResidue_of_representative b i q g hg _ _ hη,
    hypersurfaceResidue_of_representative b' i' q _ hg' _ _ hRep,
    coefficientExteriorMap_comp_apply (K := K) (B := C),
    coefficientExteriorMap_comp_apply (K := K) (B := B)]

private theorem span_mul_unit_eq (g : A) (u : Aˣ) :
    Ideal.span ({g} : Set A) = Ideal.span ({(u : A) * g} : Set A) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨((u⁻¹ : Aˣ) : A),by rw [mul_comm (u : A) g,mul_assoc,Units.mul_inv,mul_one]⟩
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨u,mul_comm _ _⟩

theorem hypersurfaceResidue_changeEquation
    (b : Basis ι A Ω[A⁄K]) (i : ι) (b' : Basis κ A Ω[A⁄K]) (i' : κ)
    (q : ℕ) (g : A) (u : Aˣ) (hg : D K A g = b i) (hg' : D K A ((u : A)*g) = b' i')
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    let Q := hypersurfaceRing g
    let Q' := hypersurfaceRing ((u : A)*g)
    let e : Q ≃ₐ[A] Q' := Ideal.quotientEquivAlgOfEq A (span_mul_unit_eq g u)
    letI : Algebra Q Q' := e.toRingEquiv.toRingHom.toAlgebra
    letI : IsScalarTower K Q Q' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    coefficientExteriorMap K Q Q' q (hypersurfaceResidue b i q g w) =
      hypersurfaceResidue b' i' q ((u : A)*g) ((u : A) • w) := by
  let Q := hypersurfaceRing g
  let Q' := hypersurfaceRing ((u : A)*g)
  let e : Q ≃ₐ[A] Q' := Ideal.quotientEquivAlgOfEq A (span_mul_unit_eq g u)
  letI : Algebra Q Q' := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower K Q Q' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A Q Q' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hg w hw
  have hRep := (logResidueRepresentative_changeEquation q g u w η).mpr hη
  change coefficientExteriorMap K Q Q' q (hypersurfaceResidue b i q g w) =
    hypersurfaceResidue b' i' q ((u : A)*g) ((u : A) • w)
  rw [hypersurfaceResidue_of_representative b i q g hg _ _ hη,
    hypersurfaceResidue_of_representative b' i' q _ hg' _ _ hRep,
    coefficientExteriorMap_comp_apply (K := K) (B := Q)]

theorem hypersurfaceResidue_changeCrossingEquations
    (b : Basis ι A Ω[A⁄K]) (i : ι) (b' : Basis κ A Ω[A⁄K]) (i' : κ)
    (q : ℕ) (g : A) (u v : Aˣ) (hg : D K A g = b i) (hg' : D K A ((u : A)*g) = b' i')
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    let Q := hypersurfaceRing g
    let Q' := hypersurfaceRing ((u : A)*g)
    let e : Q ≃ₐ[A] Q' := Ideal.quotientEquivAlgOfEq A (span_mul_unit_eq g u)
    letI : Algebra Q Q' := e.toRingEquiv.toRingHom.toAlgebra
    letI : IsScalarTower K Q Q' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    hypersurfaceResidue b' i' q ((u : A)*g) (((v*u : Aˣ) : A) • w) =
      (v : A) • coefficientExteriorMap K Q Q' q (hypersurfaceResidue b i q g w) := by
  dsimp only
  rw [Units.val_mul,mul_smul,map_smul,
    hypersurfaceResidue_changeEquation b i b' i' q g u hg hg' w hw]

#print axioms hypersurfaceResidue_restrict
#print axioms hypersurfaceResidue_changeEquation
#print axioms hypersurfaceResidue_changeCrossingEquations

end
end Mumford.Cubic

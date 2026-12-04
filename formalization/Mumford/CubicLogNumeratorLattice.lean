import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Algebra.Algebra.Operations

/-! An intrinsic numerator module for logarithmic forms. For a local
equation (t), the numerator (v) of (v/t) must satisfy
(d t wedge v in tOmega^{q+1}). The condition is independent
of the unit used to write the local equation. -/

namespace Mumford.Cubic

open KaehlerDifferential

noncomputable section

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

abbrev KaehlerExterior (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :=
  ExteriorAlgebra A Ω[A⁄K]

def logNumeratorMap (q : ℕ) (t : A) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[A]^(q+1) Ω[A⁄K]) :=
  ((LinearMap.mulLeft A (ExteriorAlgebra.ι A (D K A t))).comp
    (⋀[A]^q Ω[A⁄K]).subtype).codRestrict _ (fun v => by
      have hd : ExteriorAlgebra.ι A (D K A t) ∈ ⋀[A]^1 Ω[A⁄K] := by
        change _ ∈ (LinearMap.range (ExteriorAlgebra.ι A : Ω[A⁄K] →ₗ[A] KaehlerExterior K A)) ^ 1
        rw [pow_one]
        exact LinearMap.mem_range_self _ _
      change ExteriorAlgebra.ι A (D K A t) * v.val ∈ _
      simpa only [Nat.add_comm 1 q] using SetLike.mul_mem_graded hd v.property)

def logNumeratorLattice (q : ℕ) (t : A) : Submodule A (⋀[A]^q Ω[A⁄K]) :=
  (LinearMap.range (LinearMap.lsmul A (⋀[A]^(q+1) Ω[A⁄K]) t)).comap (logNumeratorMap (K := K) q t)

theorem mem_logNumeratorLattice (q : ℕ) (t : A) (v : ⋀[A]^q Ω[A⁄K]) :
    v ∈ logNumeratorLattice q t ↔
      ∃ w : ⋀[A]^(q+1) Ω[A⁄K], ExteriorAlgebra.ι A (D K A t) * v.val = t • w.val := by
  change (∃ w : ⋀[A]^(q+1) Ω[A⁄K], t • w = logNumeratorMap q t v) ↔ _
  exact exists_congr fun _ => ⟨fun h => (congrArg Subtype.val h).symm,fun h => Subtype.ext h.symm⟩

private theorem logNumeratorMap_mul_unit (q : ℕ) (t : A) (u : Aˣ) (v : ⋀[A]^q Ω[A⁄K]) :
    (logNumeratorMap q ((u : A) * t) v).val =
      (u : A) • (logNumeratorMap q t v).val +
        t • (ExteriorAlgebra.ι A (D K A (u : A)) * v.val) := by
  change ExteriorAlgebra.ι A (D K A ((u : A) * t)) * v.val =
    (u : A) • (ExteriorAlgebra.ι A (D K A t) * v.val) +
      t • (ExteriorAlgebra.ι A (D K A (u : A)) * v.val)
  rw [Derivation.leibniz,map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem logNumeratorLattice_mul_unit (q : ℕ) (t : A) (u : Aˣ) :
    logNumeratorLattice (K := K) q ((u : A) * t) = logNumeratorLattice q t := by
  have h (t : A) (u : Aˣ) : logNumeratorLattice (K := K) q t ≤ logNumeratorLattice q ((u : A) * t) := by
    intro v hv
    obtain ⟨w,hw⟩ := (mem_logNumeratorLattice q t v).mp hv
    have hW : (logNumeratorMap q t v).val = t • w.val := hw
    apply (mem_logNumeratorLattice q _ v).mpr
    let z := logNumeratorMap q (u : A) v
    refine ⟨w + ((u⁻¹ : Aˣ) : A) • z,?_⟩
    change (logNumeratorMap q ((u : A) * t) v).val =
      ((u : A) * t) • (w.val + ((u⁻¹ : Aˣ) : A) • z.val)
    rw [logNumeratorMap_mul_unit,hW,smul_add,smul_smul,smul_smul]
    have hu : ((u : A) * t) * ((u⁻¹ : Aˣ) : A) = t := by
      rw [mul_comm (u : A) t,mul_assoc,Units.mul_inv, mul_one]
    exact congrArg (fun x : A => ((u : A) * t) • w.val + x • z.val) hu.symm
  apply le_antisymm _ (h t u)
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using h ((u : A) * t) u⁻¹

theorem logNumeratorLattice_changeEquation (q : ℕ) (t : A) (u : Aˣ)
    (v : ⋀[A]^q Ω[A⁄K]) :
    (u : A) • v ∈ logNumeratorLattice q ((u : A) * t) ↔ v ∈ logNumeratorLattice q t := by
  rw [logNumeratorLattice_mul_unit]
  constructor
  · intro hv
    have h := Submodule.smul_mem (logNumeratorLattice (K := K) q t) ((u⁻¹ : Aˣ) : A) hv
    simpa only [smul_smul,Units.inv_mul,one_smul] using h
  · intro hv
    exact Submodule.smul_mem _ (u : A) hv

def logResidueRepresentative (q : ℕ) (t : A)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (η : ⋀[A]^q Ω[A⁄K]) : Prop :=
  ∃ z : ⋀[A]^(q+1) Ω[A⁄K], w = logNumeratorMap q t η + t • z

/-- The coefficient of the residue does not change when its local
divisor equation and its numerator are multiplied by the same unit. -/
theorem logResidueRepresentative_changeEquation (q : ℕ) (t : A) (u : Aˣ)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (η : ⋀[A]^q Ω[A⁄K]) :
    logResidueRepresentative q ((u : A) * t) ((u : A) • w) η ↔
      logResidueRepresentative q t w η := by
  have h (t : A) (u : Aˣ) (w : ⋀[A]^(q+1) Ω[A⁄K]) :
      logResidueRepresentative q t w η →
        logResidueRepresentative q ((u : A) * t) ((u : A) • w) η := by
    rintro ⟨z,hz⟩
    let ζ := logNumeratorMap q (u : A) η
    have hMap : logNumeratorMap q ((u : A) * t) η =
        (u : A) • logNumeratorMap q t η + t • ζ :=
      Subtype.ext (logNumeratorMap_mul_unit q t u η)
    refine ⟨z - ((u⁻¹ : Aˣ) : A) • ζ,?_⟩
    rw [hz,hMap,smul_add,smul_sub,smul_smul,smul_smul]
    have hu : ((u : A) * t) * ((u⁻¹ : Aˣ) : A) = t := by
      rw [mul_comm (u : A) t,mul_assoc,Units.mul_inv,mul_one]
    rw [hu]
    abel
  refine ⟨fun hw => ?_,h t u w⟩
  simpa only [← mul_assoc,Units.inv_mul,one_mul,smul_smul,one_smul] using
    h ((u : A) * t) u⁻¹ ((u : A) • w) hw

#print axioms logNumeratorLattice_mul_unit
#print axioms logNumeratorLattice_changeEquation
#print axioms logResidueRepresentative_changeEquation

end
end Mumford.Cubic

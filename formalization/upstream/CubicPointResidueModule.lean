import MumfordUpstream.CubicAnalyticPointQuotientComparison

/-! # The residue field action on the first filtered point term -/

namespace MumfordUpstream.CubicAnalyticJets

open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev R := OriginGerm 5
private abbrev m := originIdeal 5

variable {Q : Type*} [AddCommGroup Q] [Module ℂ Q]

/-- An O-linear map to a module on which the local ring acts through the
residue field kills the square of the maximal ideal on its numerator space. -/
theorem pointNumeratorQuotient_kills_square
    (q : m →ₗ[ℂ] Q)
    (hres : ∀ (a : R) (b : m), q (a • b) = valueHom 0 a • q b)
    (b : m) (hb : b.val ∈ m ^ 2) : q b = 0 := by
  let I : Ideal R :=
    { carrier := {a | ∃ h : a ∈ m, q ⟨a, h⟩ = 0}
      zero_mem' := ⟨m.zero_mem, q.map_zero⟩
      add_mem' := by
        rintro a b ⟨ha, hqa⟩ ⟨hb, hqb⟩
        refine ⟨m.add_mem ha hb, ?_⟩
        change q (⟨a, ha⟩ + ⟨b, hb⟩) = 0
        rw [q.map_add, hqa, hqb, add_zero]
      smul_mem' := by
        rintro a b ⟨hb, hqb⟩
        refine ⟨m.mul_mem_left a hb, ?_⟩
        change q (a • (⟨b, hb⟩ : m)) = 0
        rw [hres, hqb, smul_zero] }
  have hsq : m ^ 2 ≤ I := by
    rw [pow_two, Ideal.mul_le]
    intro a ha c hc
    refine ⟨m.mul_mem_left a hc, ?_⟩
    change q (a • (⟨c, hc⟩ : m)) = 0
    rw [hres, mem_originIdeal.mp ha, zero_smul]
  obtain ⟨h, hz⟩ := hsq hb
  exact hz

/-- The actual meromorphic point quotient has the four-dimensional jet
kernel when its filtered target carries the residue field action and the
covering-coordinate pole maps to zero. -/
theorem analyticDoublePoleResidueQuotient_zero_iff [FiniteDimensional ℂ Q] {f : R} (hf : f ≠ 0)
    (q : doublePoleSpace f →ₗ[ℂ] Q) (hq : Function.Surjective q) (hdim : Module.finrank ℂ Q = 4)
    (hres : ∀ (r : R) (a : m),
      q (numeratorToDoublePole hf (r • a)) = valueHom 0 r • q (numeratorToDoublePole hf a))
    (hz : q (numeratorToDoublePole hf coveringCoordinateGerm) = 0)
    (a : doublePoleSpace f) : q a = 0 ↔ doublePoleJet hf a = 0 :=
  analyticDoublePoleQuotient_zero_iff hf q hq hdim hz
    (pointNumeratorQuotient_kills_square (q.comp (numeratorToDoublePole hf).toLinearMap) hres) a

/-- In the normalized local coordinates, the class of the covering
coordinate is killed by a quotient that kills the derivative of the simple
reciprocal pole. -/
theorem pointQuotient_covering_zero_of_reciprocal_derivative {f : R} (hf : f ≠ 0)
    (hdf : derivativeGerm (Fin.last 4) f = 2 * coordinate 5 (Fin.last 4))
    (q : doublePoleSpace f →ₗ[ℂ] Q)
    (hder : ∀ a : doublePoleSpace f,
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic f)⁻¹ → q a = 0) :
    q (numeratorToDoublePole hf coveringCoordinateGerm) = 0 := by
  let z := numeratorToDoublePole hf coveringCoordinateGerm
  let D := meromorphicDerivative (Fin.last 4) (germToMeromorphic f)⁻¹
  have hz : z.val = (-1 / 2 : ℂ) • D := by
    change germToMeromorphic (coordinate 5 (Fin.last 4)) / germToMeromorphic f ^ 2 = _
    have ha : algebraMap ℂ (MeromorphicGerm 5) (-1 / 2 : ℂ) = -1 / 2 := by
      rw [map_div₀, map_neg, map_one, map_ofNat]
    rw [Algebra.smul_def, ha]
    exact coveringPole_eq_half_derivative hf hdf
  have hp : ((-2 : ℂ) • z).val = D := by
    change (-2 : ℂ) • z.val = D
    rw [hz, smul_smul]
    norm_num
  have h := hder ((-2 : ℂ) • z) hp
  rw [q.map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

#print axioms pointNumeratorQuotient_kills_square
#print axioms analyticDoublePoleResidueQuotient_zero_iff
#print axioms pointQuotient_covering_zero_of_reciprocal_derivative

end

end MumfordUpstream.CubicAnalyticJets

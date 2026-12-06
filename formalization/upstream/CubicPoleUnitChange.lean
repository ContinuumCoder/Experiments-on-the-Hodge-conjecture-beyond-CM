import MumfordUpstream.CubicAnalyticPoleQuotient

/-! Changing a local defining equation by a holomorphic unit preserves the
double-pole space and the vanishing condition on its transverse first jets. -/

namespace MumfordUpstream.CubicAnalyticJets

open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

private def multiplyNumerator (u : OriginGerm 5) (a : originIdeal 5) : originIdeal 5 :=
  ⟨u * a.val, (originIdeal 5).mul_mem_left u a.property⟩

private theorem germToMeromorphic_unit_ne_zero (u : (OriginGerm 5)ˣ) :
    germToMeromorphic (u : OriginGerm 5) ≠ 0 :=
  (u.isUnit.map germToMeromorphic).ne_zero

private theorem doublePoleMap_unit (f : OriginGerm 5) (u : (OriginGerm 5)ˣ) (a : originIdeal 5) :
    doublePoleMap ((u : OriginGerm 5) * f) (multiplyNumerator ((u : OriginGerm 5) ^ 2) a) =
      doublePoleMap f a := by
  change germToMeromorphic ((u : OriginGerm 5) ^ 2 * a.val) /
    germToMeromorphic ((u : OriginGerm 5) * f) ^ 2 = _
  rw [map_mul, map_mul, map_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (germToMeromorphic_unit_ne_zero u))

theorem doublePoleSpace_mul_unit (f : OriginGerm 5) (u : (OriginGerm 5)ˣ) :
    doublePoleSpace ((u : OriginGerm 5) * f) = doublePoleSpace f := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    let b := multiplyNumerator ((↑u⁻¹ : OriginGerm 5) ^ 2) a
    refine ⟨b, ?_⟩
    have he : multiplyNumerator ((u : OriginGerm 5) ^ 2) b = a := by
      apply Subtype.ext
      change (u : OriginGerm 5) ^ 2 * ((↑u⁻¹ : OriginGerm 5) ^ 2 * a.val) = a.val
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    rw [← doublePoleMap_unit f u b, he]
  · rintro _ ⟨a, rfl⟩
    exact ⟨multiplyNumerator ((u : OriginGerm 5) ^ 2) a, doublePoleMap_unit f u a⟩

/-- The transverse jet scales by the square of the value of the new unit,
while the meromorphic germ remains the same. -/
theorem doublePoleJet_mul_unit {f : OriginGerm 5} (hf : f ≠ 0) (u : (OriginGerm 5)ˣ)
    (a : originIdeal 5) :
    let huf : (u : OriginGerm 5) * f ≠ 0 := mul_ne_zero u.ne_zero hf
    let p := numeratorToDoublePole hf a
    let q := numeratorToDoublePole huf (multiplyNumerator ((u : OriginGerm 5) ^ 2) a)
    q.val = p.val ∧ doublePoleJet huf q = (valueHom 0 (u : OriginGerm 5)) ^ 2 • doublePoleJet hf p := by
  dsimp only
  refine ⟨doublePoleMap_unit f u a, ?_⟩
  rw [doublePoleJet_on_numerator, doublePoleJet_on_numerator]
  funext i
  change coordinateDerivative i.castSucc ((u : OriginGerm 5) ^ 2 * a.val) =
    (valueHom 0 (u : OriginGerm 5)) ^ 2 * coordinateDerivative i.castSucc a.val
  rw [coordinateDerivative_mul, map_pow, mem_originIdeal.mp a.property, zero_mul, add_zero]

theorem doublePoleJet_mul_unit_zero_iff {f : OriginGerm 5} (hf : f ≠ 0) (u : (OriginGerm 5)ˣ)
    (a : originIdeal 5) :
    let huf : (u : OriginGerm 5) * f ≠ 0 := mul_ne_zero u.ne_zero hf
    doublePoleJet huf (numeratorToDoublePole huf (multiplyNumerator ((u : OriginGerm 5) ^ 2) a)) = 0 ↔
      doublePoleJet hf (numeratorToDoublePole hf a) = 0 := by
  dsimp only
  rw [(doublePoleJet_mul_unit hf u a).2]
  have hu : valueHom 0 (u : OriginGerm 5) ≠ 0 := (u.isUnit.map (valueHom 0)).ne_zero
  simp [hu]

#print axioms doublePoleSpace_mul_unit
#print axioms doublePoleJet_mul_unit
#print axioms doublePoleJet_mul_unit_zero_iff

end

end MumfordUpstream.CubicAnalyticJets

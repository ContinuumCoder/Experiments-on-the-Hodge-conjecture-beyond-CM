import Mumford.OddRestrictionTateQuotient

/-! Hodge lifts through the actual odd restriction quotient. -/

namespace Mumford

noncomputable section

variable {A B O L : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup O] [AddCommGroup L]
  [Module ℚ A] [Module ℚ B] [Module ℚ O] [Module ℚ L]

/-- If the odd quotient has the same kernel as the geometric restriction,
then Hodge lifts for its odd restriction image give Hodge lifts for the
quotient. The lifting property of the pure Hodge restriction is supplied
by semisimplicity. -/
theorem hodge_surjects_onto_odd_quotient
    (sA : Module.End ℚ A) (sB : Module.End ℚ B) (sO : Module.End ℚ O)
    (rA : A →ₗ[ℚ] O) (rB : B →ₗ[ℚ] O) (q : A →ₗ[ℚ] L)
    (hss : sB.comp sB = LinearMap.id)
    (heA : rA.comp sA = sO.comp rA) (heB : rB.comp sB = sO.comp rB)
    (hrange : rA.range ≤ rB.range) (hodge : Submodule ℚ A) (tate : Submodule ℚ O)
    (hTate : ∀ b, sB b = -b → rB b ∈ tate)
    (hPureLift : rA.range ⊓ tate ≤ hodge.map rA)
    (hKernel : rA.ker ≤ q.ker)
    (hOddSurj : ∀ l : L, ∃ a, sA a = -a ∧ q a = l) :
    hodge.map q = ⊤ := by
  apply top_unique
  intro l _
  obtain ⟨a,ha,rfl⟩ := hOddSurj l
  have hImage : rA a ∈ rA.range ⊓ tate :=
    ⟨LinearMap.mem_range_self rA a,odd_tate_in_restriction_quotient sA sB sO rA rB
      hss heA heB hrange tate hTate a ha⟩
  obtain ⟨b,hb,hEqual⟩ := hPureLift hImage
  have hK : b-a ∈ rA.ker := by
    rw [LinearMap.mem_ker,map_sub,hEqual,sub_self]
  have hq := LinearMap.mem_ker.mp (hKernel hK)
  rw [map_sub,sub_eq_zero] at hq
  exact ⟨b,hb,hq⟩

def rationalOddPart (s : Module.End ℚ A) : Module.End ℚ A :=
  (2 : ℚ)⁻¹ • (LinearMap.id - s)

def oddRestrictionQuotient (s : Module.End ℚ A) (r : A →ₗ[ℚ] O) :
    A →ₗ[ℚ] (r.comp (rationalOddPart s)).range :=
  (r.comp (rationalOddPart s)).rangeRestrict

/-- On the exact restriction image of the odd summand, pure Hodge
classes lift every vector when the cubic supplies only middle type. -/
theorem hodge_surjects_onto_odd_restrictionImage
    (sA : Module.End ℚ A) (sB : Module.End ℚ B) (sO : Module.End ℚ O)
    (rA : A →ₗ[ℚ] O) (rB : B →ₗ[ℚ] O)
    (hsA : sA.comp sA = LinearMap.id) (hsB : sB.comp sB = LinearMap.id)
    (heA : rA.comp sA = sO.comp rA) (heB : rB.comp sB = sO.comp rB)
    (hrange : rA.range ≤ rB.range) (hodge : Submodule ℚ A) (tate : Submodule ℚ O)
    (hTate : ∀ b, sB b = -b → rB b ∈ tate)
    (hPureLift : rA.range ⊓ tate ≤ hodge.map rA) :
    hodge.map (oddRestrictionQuotient sA rA) = ⊤ := by
  let p := rationalOddPart sA
  let q := oddRestrictionQuotient sA rA
  have hOdd (a : A) : sA (p a) = -p a := by
    have hss : sA (sA a) = a := DFunLike.congr_fun hsA a
    change sA ((2 : ℚ)⁻¹ • (a - sA a)) = -((2 : ℚ)⁻¹ • (a - sA a))
    rw [map_smul,map_sub,hss,← smul_neg,neg_sub]
  have hFix (a : A) (ha : sA a = -a) : p a = a := by
    change (2 : ℚ)⁻¹ • (a - sA a) = a
    rw [ha,sub_neg_eq_add,← two_smul ℚ a,smul_smul]
    norm_num
  apply hodge_surjects_onto_odd_quotient sA sB sO rA rB q hsB heA heB hrange hodge tate hTate hPureLift
  · intro a ha
    change q a = 0
    apply Subtype.ext
    change rA ((2 : ℚ)⁻¹ • (a-sA a)) = 0
    have h := DFunLike.congr_fun heA a
    change rA (sA a) = sO (rA a) at h
    have h0 := LinearMap.mem_ker.mp ha
    rw [map_smul,map_sub,h,h0,map_zero,sub_zero,smul_zero]
  · intro v
    obtain ⟨a,ha⟩ := v.property
    refine ⟨p a,hOdd a,?_⟩
    apply Subtype.ext
    change rA (p (p a)) = v.val
    rw [hFix _ (hOdd a)]
    exact ha

#print axioms hodge_surjects_onto_odd_quotient
#print axioms hodge_surjects_onto_odd_restrictionImage

end
end Mumford

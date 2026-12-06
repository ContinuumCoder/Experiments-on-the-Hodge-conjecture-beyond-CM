import MumfordUpstream.InteriorAnnihilatorComplexification
import MumfordUpstream.PureHodgeImage
import Mumford.OddHodgeQuotientLift

/-! The Poincaré annihilator identities for an ordinary open restriction
pass to its odd quotient and to scalar extension. -/

namespace MumfordUpstream.InteriorAnnihilatorComplexification

open Mumford MumfordUpstream.PureHodgeTransport
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private theorem oddRestrictionQuotient_eq_zero_iff
    (s : Module.End ℚ V) (r : V →ₗ[ℚ] W) (x : V) :
    oddRestrictionQuotient s r x = 0 ↔ r (rationalOddPart s x) = 0 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem complexRange_subtype_eq (E : Submodule ℚ V) {L : Type*} [AddCommGroup L] [Module ℚ L]
    (e : L →ₗ[ℚ] V) (he : e.range = E) :
    (E.subtype.baseChange ℂ).range = (e.baseChange ℂ).range := by
  have h : E.subtype.range = e.range := by rw [Submodule.range_subtype,he]
  exact le_antisymm (baseChange_range_mono _ _ h.le) (baseChange_range_mono _ _ h.ge)

/-- The two annihilators of the odd restriction and the odd
compact-support extension remain exact on complexified cohomology. -/
theorem oddRestriction_complex_annihilators [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hSym : B.IsSymm) (hND : B.Nondegenerate)
    (E : Submodule ℚ V) (s : Module.End ℚ V) (r : V →ₗ[ℚ] W)
    (hAdj : ∀ a b, B (s a) b = B a (s b))
    (h : ∀ a, r a = 0 ↔ ∀ b ∈ E, B a b = 0) :
    let q := oddRestrictionQuotient s r
    let e := (rationalOddPart s).comp E.subtype
    (∀ a, q.baseChange ℂ a = 0 ↔
      ∀ b ∈ (e.baseChange ℂ).range, B.baseChange ℂ a b = 0) ∧
    (∀ b, b ∈ (e.baseChange ℂ).range ↔
      ∀ a, q.baseChange ℂ a = 0 → B.baseChange ℂ a b = 0) := by
  intro q e
  let p := rationalOddPart s
  let F := e.range
  have hP (a b : V) : B (p a) b = B a (p b) := by
    simp only [p,rationalOddPart,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
      map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,hAdj]
  have hQ (x : V) : q x = 0 ↔ ∀ y ∈ F, B x y = 0 := by
    rw [oddRestrictionQuotient_eq_zero_iff, h (p x)]
    constructor
    · rintro hx _ ⟨z,rfl⟩
      exact (hP x z).symm.trans (hx z z.property)
    · intro hx y hy
      exact (hP x y).trans (hx (p y) ⟨⟨y,hy⟩,rfl⟩)
  have hEq : (F.subtype.baseChange ℂ).range = (e.baseChange ℂ).range :=
    complexRange_subtype_eq F e rfl
  constructor
  · intro a
    rw [← hEq]
    exact baseChange_restrict_eq_zero_iff_annihilator B F q hQ a
  · intro y
    have hK : q.ker = B.orthogonal F := by
      ext a
      rw [LinearMap.mem_ker,hQ]
      change _ ↔ ∀ b ∈ F, B b a = 0
      simp only [hSym.eq]
    have hF : F = B.orthogonal q.ker := by
      rw [hK,LinearMap.BilinForm.orthogonal_orthogonal hND hSym.isRefl]
    have hDual (b : V) : F.mkQ b = 0 ↔ ∀ a ∈ q.ker, B a b = 0 := by
      change Submodule.Quotient.mk (p := F) b = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero,hF]
      rfl
    have hDual' (b : V) : F.mkQ b = 0 ↔ ∀ a ∈ q.ker, B.flip b a = 0 := hDual b
    have hFlipC (a b : ℂ ⊗[ℚ] V) :
        B.flip.baseChange ℂ a b = B.baseChange ℂ b a := by
      induction a using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
      | tmul c a =>
        induction b using TensorProduct.inductionOn with
        | add b d hb hd => simp only [map_add,LinearMap.add_apply,hb,hd]
        | tmul d b => rw [LinearMap.BilinForm.baseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, mul_comm c d]; rfl
    let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
    let : Module.Flat ℚ ℂ := Module.Flat.of_free
    have he : (F.mkQ.baseChange ℂ).ker = (F.subtype.baseChange ℂ).range := by
      have hg : (F.mkQ.baseChange ℂ).ker = (F.mkQ.ker.subtype.baseChange ℂ).range :=
        Module.Flat.ker_lTensor_eq ℂ ℂ F.mkQ
      rw [hg,Submodule.ker_mkQ]
    have hf : (q.baseChange ℂ).ker = (q.ker.subtype.baseChange ℂ).range :=
      Module.Flat.ker_lTensor_eq ℂ ℂ q
    rw [← hEq, ← he, LinearMap.mem_ker]
    rw [baseChange_restrict_eq_zero_iff_annihilator B.flip q.ker F.mkQ hDual' y, ← hf]
    simp only [hFlipC,LinearMap.mem_ker]

#print axioms oddRestriction_complex_annihilators

end
end MumfordUpstream.InteriorAnnihilatorComplexification

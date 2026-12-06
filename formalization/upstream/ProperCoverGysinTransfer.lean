import MumfordUpstream.GenericallyFiniteProperCoverLift

/-! Gysin images descend along a generically finite lift of a proper cover. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open Mumford.Betti OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A proper cover whose image contains the generic image of a smooth
source also contains its entire rational Gysin image. -/
theorem pushforward_range_le_properCover {X F E : Variety}
    (f : F.toOver ⟶ X.toOver) (j : E.toOver ⟶ X.toOver) [IsProper j.left]
    (hη : f.left (genericPoint F.carrier) ∈ range j.left)
    (l m n : ℕ) (hF : l + n = 2 * F.complexDimension) (hE : m + n = 2 * E.complexDimension)
    (q : ℕ) (hX : q + n = 2 * X.complexDimension) :
    (pushforward f l q n hF hX).range ≤ (pushforward j m q n hE hX).range := by
  obtain ⟨R,a,b,hComm,hGen,hDim,hDegree⟩ := exists_genericallyFinite_properCoverLift f j hη
  have hR : l + n = 2 * R.complexDimension := hDim.symm ▸ hF
  let d : ℚ := (a.left.residueDegree (genericPoint R.carrier) : ℚ)
  have hd : d ≠ 0 := by
    change (a.left.residueDegree (genericPoint R.carrier) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt hDegree)
  intro z hz
  obtain ⟨x,rfl⟩ := hz
  let y := d⁻¹ • pullback a l x
  have hy : pushforward a l l n hR hF y = x := by
    dsimp only [y]
    rw [map_smul,pushforward_pullback_of_genericPoint a (projectiveMap_isProper a) hGen l n hR hF]
    change d⁻¹ • (d • x) = x
    rw [smul_smul,inv_mul_cancel₀ hd,one_smul]
  refine ⟨pushforward b l m n hR hE y,?_⟩
  rw [pushforward_comp_eval b j l m q n hR hE hX,hComm.symm,← pushforward_comp_eval a f l l q n hR hF hX,hy]

#print axioms pushforward_range_le_properCover

end
end Mumford.Coniveau

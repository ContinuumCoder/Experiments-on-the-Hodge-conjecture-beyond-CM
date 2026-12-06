import MumfordUpstream.AffineCartierEquationOnImage

/-! A principal equation of a closed Cartier divisor is a unit on every
subopen of its complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem isUnit_cartierEquation_restrict_offDivisor {X D : Scheme.{0}} (c : D ⟶ X) [IsClosedImmersion c]
    (U : X.affineOpens) (W : X.Opens) (hWU : W ≤ U.1) (hW : ∀ d : D, c d ∉ W)
    (t : Γ(X,U.1)) (ht : RingHom.ker (c.app U.1).hom = Ideal.span {t}) :
    IsUnit (X.presheaf.map (homOfLE hWU).op t) := by
  let B := X.basicOpen t
  have hWB : W ≤ B := by
    intro x hx
    by_contra hn
    have hm : x ∈ c.ker.support := by
      apply (c.ker.mem_support_iff_of_mem (hWU hx)).mpr
      rw [Scheme.Hom.ker_apply,ht,X.zeroLocus_span,X.zeroLocus_singleton]
      exact hn
    change x ∈ (c.ker.support : Set X) at hm
    rw [c.support_ker,c.isClosedEmbedding.isClosed_range.closure_eq] at hm
    obtain ⟨y,rfl⟩ := hm
    exact hW y hx
  have hB : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) := X.toRingedSpace.isUnit_res_basicOpen t
  let i := (homOfLE (X.basicOpen_le t)).op
  let j := (homOfLE hWB).op
  have he : i ≫ j = (homOfLE hWU).op := Subsingleton.elim _ _
  have h := hB.map (X.presheaf.map j).hom
  change IsUnit ((X.presheaf.map j) ((X.presheaf.map i) t)) at h
  rw [← CommRingCat.comp_apply,← X.presheaf.map_comp,he] at h
  exact h

#print axioms isUnit_cartierEquation_restrict_offDivisor

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

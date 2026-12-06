import MumfordUpstream.PrincipalIdealProductFactors
import OAI.AlgebraicGeometry.Resolution.Blowups.Disjoint.FactorBlowupIso

/-! A nonzero locally principal product on an integral scheme has locally principal factors. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Resolution.Blowups
open Locally.PrincipalIdealSheaf.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem locallyPrincipalIdealSheaf_left_factor {X : Scheme} [IsIntegral X]
    (I J : X.IdealSheafData) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hP : LocallyPrincipalIdealSheaf (I * J)) : LocallyPrincipalIdealSheaf I := by
  intro x
  obtain ⟨U, hx, a, ha⟩ := hP x
  let : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  have hN : (I * J).ideal U ≠ ⊥ :=
    Blowup.BlowupRestriction.Construction.nonzero_idealSheaf_on_affineOpen _
      (Integral.IdealSheafProducts.Construction.idealSheaf_mul_ne_bot I J hI hJ) U
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (ha.trans Ideal.span_singleton_zero)
  let g := (X.presheaf.germ U.1 x hx).hom
  let p := Ideal.comap g (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  have hp : p ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  obtain ⟨y, _, u, hu, hGen⟩ := exists_principal_left_factor_after_inverting
    (I.ideal U) (J.ideal U) p hp a ha0 ha
  have hxV : x ∈ X.basicOpen u := (X.mem_basicOpen u x hx).2 (IsLocalRing.notMem_maximalIdeal.mp hu)
  let V : X.affineOpens := ⟨X.basicOpen u, U.2.basicOpen u⟩
  let hVU : V ≤ U := X.basicOpen_le u
  let f := (X.presheaf.map (homOfLE (show V.1 ≤ U.1 from hVU)).op).hom
  have hf : IsUnit (f u) := RingedSpace.isUnit_res_basicOpen _ u
  refine ⟨V, hxV, f y, ?_⟩
  rw [← I.map_ideal hVU]
  exact hGen f hf

#print axioms locallyPrincipalIdealSheaf_left_factor

end
end MumfordUpstream

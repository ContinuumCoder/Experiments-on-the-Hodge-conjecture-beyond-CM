import MumfordUpstream.EtaleFibreOpen
import MumfordUpstream.PolynomialFibrePrincipalOpen

/-! A fibre over a selected point of an étale cover of the affine
line is cut out by the original scalar parameter on an open of the
ambient family. -/

namespace MumfordUpstream.PolynomialFibrePrincipalOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MumfordUpstream.EtaleFibreOpen
open scoped Polynomial

noncomputable section

/-- Restrict the base to an open containing the chosen point and
excluding the other points over its parameter value. The exact fibre
of the restricted ambient family is then the polynomial base change. -/
theorem exists_principalFibreNeighborhood {k : Type} [CommRing k] {E X T : Scheme.{0}}
    (f : E ⟶ Spec (.of k[X])) [Etale f] {c : k} (e : Spec (.of k) ⟶ E)
    (he : e ≫ f = evalPoint c) (g : X ⟶ E) (i : T ⟶ X) (s : T ⟶ Spec (.of k))
    (h : IsPullback i s g e) :
    ∃ (U : E.Opens) (j : T ⟶ (g ⁻¹ᵁ U).toScheme),
      j ≫ (g ⁻¹ᵁ U).ι = i ∧ IsPullback j s ((g ∣_ U) ≫ U.ι ≫ f) (evalPoint c) := by
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  obtain ⟨U, eU, heU, hE⟩ := exists_fibreOpen f (evalPoint c) e he
  have hU : IsPullback (g ⁻¹ᵁ U).ι (g ∣_ U) g U.ι := (isPullback_morphismRestrict g U).flip
  have h' : IsPullback i s g (eU ≫ U.ι) := heU.symm ▸ h
  have hCond : i ≫ g = (s ≫ eU) ≫ U.ι := h'.w.trans (Category.assoc _ _ _).symm
  let j := hU.lift i (s ≫ eU) hCond
  have hLift : IsPullback j s (g ∣_ U) eU := h'.of_right' hU
  refine ⟨U, j, hU.lift_fst i (s ≫ eU) hCond, ?_⟩
  simpa only [Category.comp_id] using hLift.paste_vert hE

#print axioms exists_principalFibreNeighborhood

end

end MumfordUpstream.PolynomialFibrePrincipalOpen


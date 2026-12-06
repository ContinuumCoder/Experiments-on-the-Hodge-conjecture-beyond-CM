import MumfordUpstream.AlgebraicAffineResidueSheaf
import MumfordUpstream.AffineQuasiCoherentSectionExactness

/-! The affine residue sequence is short exact in the category of actual
algebraic module sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open MumfordUpstream.AffineQuasiCoherentSectionMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]
variable (c : AffineCrossingData A ι)

/-- The residue sequence of logarithmic sheaves with poles on the boundary
and the strict divisor, with the latter embedded by closed pushforward. -/
def logResidueShortComplex (q : ℕ) : ShortComplex (Spec (.of A)).Modules :=
  ShortComplex.mk (c.logSheafInclusion q) (c.logSheafResidue q) (by
    let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
    let G := moduleSpecΓFunctor (R := CommRingCat.of A)
    let : G.PreservesZeroMorphisms := moduleSpecΓPreservesZeroMorphisms
    apply hom_ext_of_sections (affineCartierLogModule_fromTilde_isIso A (q+1) c.t c.boundaryRegular)
    change G.map (c.logSheafInclusion q ≫ c.logSheafResidue q) = G.map 0
    rw [Functor.map_comp]
    rw [show G.map (c.logSheafInclusion q) = c.inclusionSectionMap q from c.logSheafInclusion_onSections q,
      show G.map (c.logSheafResidue q) = c.residueSectionMap q from c.logSheafResidue_onSections q,
      Functor.map_zero]
    exact (c.logSectionsShortComplex q).zero)

theorem logResidueShortComplex_shortExact (q : ℕ) : (c.logResidueShortComplex q).ShortExact := by
  let Z := c.logResidueShortComplex q
  let G := moduleSpecΓFunctor (R := CommRingCat.of A)
  let : G.PreservesZeroMorphisms := moduleSpecΓPreservesZeroMorphisms
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  let : Module.Free c.S Ω[c.S⁄ℂ] := Module.Free.of_basis c.tangentFrame
  have h₁ : IsIso Z.X₁.fromTildeΓ := affineCartierLogModule_fromTilde_isIso A _ _ c.boundaryRegular
  have h₂ : IsIso Z.X₂.fromTildeΓ := affineCartierLogModule_fromTilde_isIso A _ _
    (c.normalRegular.mul c.boundaryRegular)
  have h₃ : IsIso Z.X₃.fromTildeΓ := by
    let : IsIso (c.strictBoundaryLogSheaf q).fromTildeΓ :=
      affineCartierLogModule_fromTilde_isIso c.S _ _ c.boundaryRegularOnStrict
    exact isIso_fromTildeΓ_pushforward _ _
  let e : c.logSectionsShortComplex q ≅ Z.map G := ShortComplex.isoMk
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      change G.map (c.logSheafInclusion q) = c.inclusionSectionMap q
      exact c.logSheafInclusion_onSections q)
    (by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      change G.map (c.logSheafResidue q) = c.residueSectionMap q
      exact c.logSheafResidue_onSections q)
  exact shortExact_of_sections (A := .of A) Z h₁ h₂ h₃
    (ShortComplex.shortExact_of_iso e (c.logSectionsShortComplex_shortExact q))

#print axioms logResidueShortComplex_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

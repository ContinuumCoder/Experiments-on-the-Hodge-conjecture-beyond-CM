import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction
import OAI.AlgebraicGeometry.Cycles.Functoriality.Covering
import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology

/-! # The finite covering on the punctured parameter curve -/

namespace MumfordUpstream.CurveAnalyticMultisection

open CategoryTheory AlgebraicGeometry Set
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality
open AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

/-- A finite étale multisection on the open of its smooth projective
completion yields the finite topological covering of the same open.
The completion may be ramified above the omitted points. -/
theorem restrictedFiniteEtale_isCoveringMap {E B : Variety} (f : E.toOver ⟶ B.toOver)
    (V : B.toOver.left.Opens) [Nonempty V] [Nonempty (f.left ⁻¹ᵁ V)]
    (hfin : IsFinite (f.left ∣_ V)) (hét : Etale (f.left ∣_ V)) :
    let ν := schemeComplexPoints.map (restrictedSchemeMap f V)
    IsCoveringMap ν ∧ ∀ y, (ν ⁻¹' {y}).Finite := by
  let U := f.left ⁻¹ᵁ V
  let A := openSchemeOver E.toOver U
  let C := openSchemeOver B.toOver V
  let g := restrictedSchemeMap f V
  let ν := schemeComplexPoints.map g
  let : IsIntegral E.toOver.left := E.property
  let : IsIntegral B.toOver.left := B.property
  let : Nonempty A.left := inferInstanceAs (Nonempty U)
  let : Nonempty C.left := inferInstanceAs (Nonempty V)
  let : IsIntegral A.left := isIntegral_of_isOpenImmersion U.ι
  let : IsIntegral C.left := isIntegral_of_isOpenImmersion V.ι
  let : Smooth E.toOver.hom := E.presentation.smooth
  let : Smooth B.toOver.hom := B.presentation.smooth
  let : Smooth A.hom := inferInstanceAs (Smooth (U.ι ≫ E.toOver.hom))
  let : Smooth C.hom := inferInstanceAs (Smooth (V.ι ≫ B.toOver.hom))
  let : T2Space (schemeComplexPoints A) := (openSchemePointHomeomorph E.toOver U).isEmbedding.t2Space
  let : IsFinite g.left := hfin
  let : Etale g.left := hét
  let : IsAffineHom g.left := inferInstance
  have hproper : IsProperMap ν := restrictedSchemeMap_isProperMap f
    (schemeComplexPoints.continuous_map f).isProperMap V
  have hlocal : IsLocalHomeomorph ν :=
    (IntrinsicEtale.Construction.isLocalDiffeomorph_nativeScheme_affineEtale g).isLocalHomeomorph
  exact ⟨Covering.Construction.covering_of_proper_localHomeomorph ν hproper hlocal,
    Covering.Construction.finite_fiber_of_proper_localHomeomorph ν hproper hlocal⟩

#print axioms restrictedFiniteEtale_isCoveringMap

end

end MumfordUpstream.CurveAnalyticMultisection

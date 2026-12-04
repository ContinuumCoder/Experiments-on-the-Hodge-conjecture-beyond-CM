import MumfordUpstream.CubicFacetPoleResidues
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy

/-! On the complement of the two coordinate axes in the affine
Newton chart, the involution on the quadratic coordinate is
homotopic to the identity through maps preserving the equation. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open CategoryTheory Polynomial
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option maxHeartbeats 1200000

variable (κ δ : ℂ) (φ ψ : ℂ[X])

abbrev FacetCoordinates := ℂ × ℂ × ℂ × ℂ

private def facetValue (x : FacetCoordinates) : ℂ :=
  facetEquation κ δ φ ψ x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The ordinary complement where the two axis coordinates are units. -/
def puncturedFacet : TopCat := TopCat.of {x : FacetCoordinates //
  κ * x.2.2.1 * x.2.2.2 ≠ 0 ∧ facetValue κ δ φ ψ x ≠ 0}

variable {κ δ φ ψ}

private abbrev X := puncturedFacet κ δ φ ψ

private def coordinateChange (a : ℂ) (x : X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) :
    FacetCoordinates :=
  let z := x.val.1
  let p := x.val.2.1
  let q := x.val.2.2.1
  let r := x.val.2.2.2
  (a * z, p + (z ^ 2 - (a * z) ^ 2) / (κ * q * r), q, r)

private theorem coordinateChange_keepsFacet (a : ℂ) (x : X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) :
    facetValue κ δ φ ψ (coordinateChange a x) = facetValue κ δ φ ψ x.val := by
  unfold facetValue coordinateChange facetEquation
  dsimp
  have h := div_mul_cancel₀ (x.val.1 ^ 2 - (a * x.val.1) ^ 2) x.property.1
  linear_combination h

private def homotopyValues (a : ℂ) (x : X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) :
    X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) :=
  ⟨coordinateChange a x, x.property.1, coordinateChange_keepsFacet a x ▸ x.property.2⟩

private theorem continuous_homotopyValues :
    Continuous (fun ax : ℂ × X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) =>
      homotopyValues ax.1 ax.2) := by
  apply Continuous.subtype_mk
  let u : ℂ × X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) → FacetCoordinates := fun ax => ax.2.val
  have hu : Continuous u := continuous_subtype_val.comp continuous_snd
  have hDiv : Continuous (fun ax : ℂ × X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) =>
      ((u ax).1 ^ 2 - (ax.1 * (u ax).1) ^ 2) / (κ * (u ax).2.2.1 * (u ax).2.2.2)) :=
    ((hu.fst.pow 2).sub ((continuous_fst.mul hu.fst).pow 2)).div
      ((continuous_const.mul hu.snd.snd.fst).mul hu.snd.snd.snd) (fun ax => ax.2.property.1)
  exact (continuous_fst.mul hu.fst).prodMk ((hu.snd.fst.add hDiv).prodMk hu.snd.snd)

/-- The literal sign involution in (z) on the two-axis complement. -/
def facetSign (κ δ : ℂ) (φ ψ : ℂ[X]) : puncturedFacet κ δ φ ψ ⟶ puncturedFacet κ δ φ ψ :=
  TopCat.ofHom ⟨homotopyValues (-1),
    continuous_homotopyValues.comp (continuous_const.prodMk continuous_id)⟩

theorem facetSign_coordinates (x : X (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) :
    (facetSign κ δ φ ψ x).val = (-x.val.1, x.val.2) := by
  change coordinateChange (-1) x = _
  simp [coordinateChange]

private def parameter (t : unitInterval) : ℂ := 1 - 2 * (t.val : ℂ)

private theorem continuous_parameter : Continuous parameter :=
  continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))

private def signHomotopy : TopCat.Homotopy
    (𝟙 (puncturedFacet κ δ φ ψ)) (facetSign κ δ φ ψ) where
  toFun t := homotopyValues (parameter t.1) t.2
  continuous_toFun := continuous_homotopyValues.comp ((continuous_parameter.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := by
    apply Subtype.ext
    change coordinateChange (parameter 0) x = x.val
    simp [parameter, coordinateChange]
  map_one_left x := by
    change homotopyValues (parameter 1) x = homotopyValues (-1) x
    congr 1
    norm_num [parameter]

/-- All ordinary Betti cohomology on the two-axis complement is even
for the involution. No assertion about the whole Newton chart is used. -/
theorem facetSign_singularCohomology_eq (n : ℕ) :
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (facetSign κ δ φ ψ) n =
      Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (𝟙 (puncturedFacet κ δ φ ψ)) n :=
  (Homotopy.singularCohomologyPullback_eq (ModuleCat.of ℂ ℂ) signHomotopy n).symm

#print axioms facetSign_coordinates
#print axioms facetSign_singularCohomology_eq

end

end MumfordUpstream.CubicFacetPoleResidues

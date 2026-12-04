import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.Gluing
import MumfordUpstream.CubicProjectiveBaseLocalization

/-! # The algebraic ambient fivefold of the compact cubic model -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicProjectiveBaseTransition CubicProjectiveBaseLocalization

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev chartBase := Polynomial ℂ
abbrev overlapBase := LaurentPolynomial ℂ
abbrev affineBaseModel := Proj (gradedCoordinates chartBase)
abbrev puncturedBaseModel := Proj (gradedCoordinates overlapBase)

private def baseParameterUnit : overlapBaseˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

abbrev cubicParameterUnit := baseParameterUnit

@[simp] theorem coe_cubicParameterUnit :
    (cubicParameterUnit : overlapBase) = LaurentPolynomial.T 1 := rfl

@[simp] theorem coe_cubicParameterUnit_inv :
    (↑cubicParameterUnit⁻¹ : overlapBase) = LaurentPolynomial.T (-1) := rfl

/-- Coordinates of the infinity-to-finite map, in the order `e,b,f,X,z`. -/
def finiteCoordinateScales : Fin 5 → overlapBaseˣ :=
  ![baseParameterUnit, 1, 1, baseParameterUnit, baseParameterUnit⁻¹]

def baseInversion : overlapBase ≃+* overlapBase :=
  (LaurentPolynomial.invert (R := ℂ)).toRingEquiv

theorem finiteBaseCoordinate :
    baseInversion (algebraMap chartBase overlapBase Polynomial.X) = LaurentPolynomial.T (-1) := by
  simp [baseInversion]

def overlapToInfinity : puncturedBaseModel ⟶ affineBaseModel :=
  coefficientProjectiveMap (algebraMap chartBase overlapBase)

instance overlapToInfinity_open : IsOpenImmersion overlapToInfinity :=
  coefficientLocalization_openImmersion (Polynomial.X : chartBase)

def overlapToFinite : puncturedBaseModel ⟶ affineBaseModel :=
  (projectiveDiagonalIso finiteCoordinateScales).hom ≫
    (coefficientProjectiveIso baseInversion).hom ≫ overlapToInfinity

instance overlapToFinite_open : IsOpenImmersion overlapToFinite := by
  unfold overlapToFinite
  infer_instance

def overlapToChart (j : Bool) : puncturedBaseModel ⟶ affineBaseModel :=
  if j then overlapToInfinity else overlapToFinite

private theorem overlapToChart_open (j : Bool) : IsOpenImmersion (overlapToChart j) := by
  cases j
  · exact overlapToFinite_open
  · exact overlapToInfinity_open

def ambientDiagram : WidePushoutShape Bool ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan puncturedBaseModel (fun _ => affineBaseModel) overlapToChart

instance ambientDiagram_map_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion (ambientDiagram.map f) := by
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 (ambientDiagram.obj i))
    infer_instance
  | init j => exact overlapToChart_open j

/-- The ambient scheme obtained by gluing the two projective four-spaces
over the affine base charts along the actual punctured-base transition. -/
abbrev cubicAmbientScheme : Scheme.{0} := colimit ambientDiagram

def chartImmersion (j : Bool) : affineBaseModel ⟶ cubicAmbientScheme :=
  colimit.ι ambientDiagram (some j)

set_option backward.isDefEq.respectTransparency false in
instance chartImmersion_open (j : Bool) : IsOpenImmersion (chartImmersion j) :=
  inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover ambientDiagram).f (some j)))

def overlapImmersion : puncturedBaseModel ⟶ cubicAmbientScheme := colimit.ι ambientDiagram none

set_option backward.isDefEq.respectTransparency false in
instance overlapImmersion_open : IsOpenImmersion overlapImmersion :=
  inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover ambientDiagram).f none))

private theorem overlap_comm (j : Bool) : overlapToChart j ≫ chartImmersion j = overlapImmersion :=
  colimit.w ambientDiagram (WidePushoutShape.Hom.init j)

theorem ambientChartOverlap_comm (j : Bool) : overlapToChart j ≫ chartImmersion j = overlapImmersion :=
  overlap_comm j

abbrev finiteOpen := (chartImmersion false).opensRange
abbrev infinityOpen := (chartImmersion true).opensRange

theorem baseOpens_cover : finiteOpen ⊔ infinityOpen = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ finiteOpen ∨ x ∈ infinityOpen
  obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective ambientDiagram x
  cases j with
  | none =>
    left
    refine ⟨overlapToFinite y, ?_⟩
    exact (congrArg (fun g => g y) (overlap_comm false)).trans hy
  | some j =>
    cases j
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩

theorem overlap_opensRange : overlapImmersion.opensRange = finiteOpen ⊓ infinityOpen := by
  apply le_antisymm
  · apply le_inf
    · rintro _ ⟨y, rfl⟩
      exact ⟨overlapToFinite y, congrArg (fun g => g y) (overlap_comm false)⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨overlapToInfinity y, congrArg (fun g => g y) (overlap_comm true)⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hx.1
    obtain ⟨z, hz⟩ := hx.2
    have h : colimit.ι ambientDiagram (some false) y = colimit.ι ambientDiagram (some true) z := hy.trans hz.symm
    obtain ⟨j, jf, ji, w, hw, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff ambientDiagram).mp h
    cases j with
    | none =>
      have he : jf = WidePushoutShape.Hom.init false := Subsingleton.elim _ _
      subst jf
      refine ⟨w, ?_⟩
      exact ((congrArg (fun g => g w) (overlap_comm false)).symm.trans
        (congrArg (chartImmersion false) hw)).trans hy
    | some j =>
      cases j
      · cases ji
      · cases jf

def baseOpenIso (j : Bool) : affineBaseModel ≅ (chartImmersion j).opensRange.toScheme :=
  IsOpenImmersion.isoOfRangeEq (chartImmersion j) (chartImmersion j).opensRange.ι (by
    change ((chartImmersion j).opensRange : Set cubicAmbientScheme) = _
    rw [← Scheme.Hom.coe_opensRange, (chartImmersion j).opensRange.opensRange_ι])

def overlapOpenIso : puncturedBaseModel ≅ (finiteOpen ⊓ infinityOpen).toScheme :=
  IsOpenImmersion.isoOfRangeEq overlapImmersion (finiteOpen ⊓ infinityOpen).ι (by
    change (overlapImmersion.opensRange : Set cubicAmbientScheme) = _
    rw [overlap_opensRange, ← Scheme.Hom.coe_opensRange, (finiteOpen ⊓ infinityOpen).opensRange_ι])

#print axioms cubicAmbientScheme
#print axioms baseOpens_cover
#print axioms overlapOpenIso

end

end MumfordUpstream.CubicAlgebraicAmbient

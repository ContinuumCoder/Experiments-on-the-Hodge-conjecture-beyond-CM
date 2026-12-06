import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothAffineCharts

/-! A smooth affine map to affine space has native analytic charts
in which all coordinates of the base are among the free coordinates. -/

namespace MumfordUpstream.RelativeSmoothAffineCoordinate

open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open Set
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
  [Algebra (MvPolynomial ι ℂ) A] [IsScalarTower ℂ (MvPolynomial ι ℂ) A]

/-- In the resulting local chart, evaluation of each original base
coordinate is exactly the corresponding coordinate projection. All
other regular functions are analytic in the inverse chart. -/
theorem exists_relativeSmoothAffineCoordinate [Algebra.Smooth (MvPolynomial ι ℂ) A]
    (x : affineComplexPoints A) :
    ∃ (J : Type) (_ : Fintype J) (j : ι ↪ J) (U : OpenPartialHomeomorph (affineComplexPoints A) (J → ℂ)),
      x ∈ U.source ∧
      (∀ y ∈ U.source, ∀ i, U y (j i) = y (algebraMap (MvPolynomial ι ℂ) A (MvPolynomial.X i))) ∧
      (∀ u : J, ∃ (a : A) (k : ℕ) (g : A), ∀ y ∈ U.source,
        y g ≠ 0 ∧ U y u = y a / (y g)^k) ∧
      ∀ a : A, ContDiffOn ℂ ω (fun z => U.symm z a) U.target := by
  classical
  let B := MvPolynomial ι ℂ
  let _ : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime x.toRingHom
  obtain ⟨g,hg,hgStd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth B (RingHom.ker x.toRingHom)
  have hg' : x g ≠ 0 := hg
  let G := Localization.Away g
  let _ : Algebra.IsStandardSmooth B G := hgStd
  obtain ⟨I,S,hS,hI,⟨Q⟩⟩ := Algebra.IsStandardSmooth.out (R := B) (S := G)
  let _ : Finite I := hI
  let _ : Finite S := hS
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype S := Fintype.ofFinite S
  let T : Algebra.SubmersivePresentation ℂ B ι PEmpty.{1} :=
    Algebra.SubmersivePresentation.mvPolynomial ℂ ι
  let P := Q.comp T
  let J := JacobianRegularity.FreeCoordinates P.map
  let j : ι ↪ J :=
    ⟨fun i => ⟨Sum.inr i, by
      rintro ⟨a,ha⟩
      cases a with
      | inl a =>
        change Sum.inl (Q.map a) = Sum.inr i at ha
        cases ha
      | inr a => exact a.elim⟩,
      fun _ _ h => Sum.inr.inj (congrArg Subtype.val h)⟩
  let xg := OAI.AlgebraicGeometry.Foundations.Scheme.LocalizationComplexPoints.Algebraic.localizePoint x g hg'
  obtain ⟨e,he,hCoord,hAnalytic⟩ := SmoothAffineCharts.exists_standardSmooth_point_chart P xg
  let k := affineComplexPoints.localizationRestriction g
  let hk := affineComplexPoints.isOpenEmbedding_localizationRestriction g
  let U := e.lift_openEmbedding hk
  refine ⟨J,inferInstance,j,U,?_,?_,?_,?_⟩
  · change x ∈ k '' e.source
    exact ⟨xg,he,OAI.AlgebraicGeometry.Foundations.Scheme.LocalizationComplexPoints.Algebraic.localizePoint_comp x g hg'⟩
  · intro y hy i
    change y ∈ k '' e.source at hy
    obtain ⟨yg,_,rfl⟩ := hy
    change (e.lift_openEmbedding hk) (k yg) (j i) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply,hCoord]
    change yg (algebraMap B G (MvPolynomial.X i)) =
      yg (algebraMap A G (algebraMap B A (MvPolynomial.X i)))
    rw [IsScalarTower.algebraMap_apply B A G]
  · intro u
    refine ⟨(IsLocalization.Away.sec g (P.val u.val)).1,
      (IsLocalization.Away.sec g (P.val u.val)).2, g, ?_⟩
    intro y hy
    change y ∈ k '' e.source at hy
    obtain ⟨yg,_,rfl⟩ := hy
    refine ⟨(affineComplexPoints.localizationPointHomeomorph g yg).property, ?_⟩
    change (e.lift_openEmbedding hk) (k yg) u = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply,hCoord]
    exact SmoothAffineCharts.localizedPoint_eval_eq_div g yg (P.val u.val)
  · intro a
    change ContDiffOn ℂ ω (fun z => e.symm z (algebraMap A G a)) e.target
    exact hAnalytic _

#print axioms exists_relativeSmoothAffineCoordinate

end
end MumfordUpstream.RelativeSmoothAffineCoordinate

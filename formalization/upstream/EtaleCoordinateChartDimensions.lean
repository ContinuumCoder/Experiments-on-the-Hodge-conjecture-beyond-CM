import MumfordUpstream.CurveEtaleRelativeDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Unramified.LocalStructure

/-! The dimension of an integral projective variety from actual étale affine coordinates. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open MumfordUpstream.CurveSmoothRelativeProductModel

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev CS := Over ProjectiveSpace.complexBase

private abbrev coordinateSpace (σ : Type) : CS :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ))))

private instance (σ : Type) : IsIntegral (coordinateSpace σ).left :=
  inferInstanceAs (IsIntegral (Spec (.of (MvPolynomial σ ℂ))))

theorem coordinateSpace_transcendenceDimension (σ : Type) [Fintype σ] :
    TranscendenceDimension.schemeTranscendenceDimension (coordinateSpace σ).hom = Fintype.card σ := by
  let A := MvPolynomial σ ℂ
  let S := Spec (.of A)
  let : Nonempty (⊤ : S.Opens) := ⟨⟨(⊥ : PrimeSpectrum A),trivial⟩⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  let : Algebra ℂ Γ(S, ⊤) := SpecScalarTransport.specSectionScalarAlgebra f ⊤
  let e : Γ(S, ⊤) ≃ₐ[ℂ] A :=
    { __ := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      commutes' := fun k => by
        change (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop) ≫
          (Scheme.ΓSpecIso (.of A)).hom) k = _
        rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        rfl }
  change TranscendenceDimension.schemeTranscendenceDimension f = _
  rw [TranscendenceDimension.schemeTranscendenceDimension_eq_affineSections f ⊤ (isAffineOpen_top S),
    e.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp

/-- A single integral open étale over a polynomial affine space
computes the complex dimension of its ambient projective variety. -/
theorem complexDimension_eq_of_etale_coordinate_open (W : Variety) {T : CS} [IsIntegral T.left]
    {σ : Type} [Fintype σ] (i : T ⟶ W.toOver) [IsOpenImmersion i.left]
    (q : T ⟶ coordinateSpace σ) [Etale q.left] : W.complexDimension = Fintype.card σ := by
  let : IsIntegral W.toOver.left := W.property
  have hDense : DenseRange q.left := by
    change Dense (range q.left)
    have hOpen : IsOpen (range q.left) := by
      simpa only [image_univ] using q.left.isOpenMap _ isOpen_univ
    exact hOpen.dense (range_nonempty q.left)
  have hGeneric : q.left (genericPoint T.left) = genericPoint (coordinateSpace σ).left := by
    apply IsGenericPoint.eq _ (genericPoint_spec (coordinateSpace σ).left)
    simpa only [image_univ,hDense.closure_range] using (genericPoint_spec T.left).image q.left.continuous
  let : LocallyQuasiFinite q.left := ⟨by
    intro U hU V hV hVU
    let φ := (q.left.appLE U V hVU).hom
    let : Algebra Γ((coordinateSpace σ).left,U) Γ(T.left,V) := φ.toAlgebra
    let : Algebra.Etale Γ((coordinateSpace σ).left,U) Γ(T.left,V) :=
      (q.left.etale_appLE hU hV hVU).toAlgebra
    exact RingHom.quasiFinite_algebraMap.mpr inferInstance⟩
  have hField := schemeTranscendenceDimension_quasiFinite q.left (coordinateSpace σ).hom hGeneric
  have hOpen := OpenFunctionField.schemeTranscendenceDimension_openImmersion i.left W.toOver.hom
  rw [i.w] at hOpen
  rw [q.w] at hField
  exact W.complexDimension_eq_transcendenceDimension.trans
    (hOpen.symm.trans (hField.trans (coordinateSpace_transcendenceDimension σ)))

#print axioms coordinateSpace_transcendenceDimension
#print axioms complexDimension_eq_of_etale_coordinate_open

end
end MumfordUpstream

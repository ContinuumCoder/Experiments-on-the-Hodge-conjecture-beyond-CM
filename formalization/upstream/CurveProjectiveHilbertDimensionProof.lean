import MumfordUpstream.CurveHilbertDimensionBounds
import MumfordUpstream.CurveHilbertPolynomialDegreeSections
import MumfordUpstream.CurveProjectiveHomogeneousSupport
import MumfordUpstream.CurveProjectiveChartConeDimension
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Flat.ProjectiveIdealSheaves

/-! The degree of the native Hilbert polynomial bounds the support of
every projective fibre and gives equality for an integral fibre. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HomogeneousLocalization
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open ChartHomogeneousIdeal.GradedHilbert Hilbert.Polynomial.GradedHilbert
open Graded.Quotient.GradedHilbert Projective.Quotient.GradedHilbert
open Projective.Flatness.GradedHilbert Flat.ProjectiveIdealSheaves.GradedHilbert

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem spec_transcendenceDimension {K A : Type} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] :
    TranscendenceDimension.schemeTranscendenceDimension
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) = (Algebra.trdeg K A).toNat := by
  let S := Spec (.of A)
  let : Nonempty (⊤ : S.Opens) := ⟨⟨(⊥ : PrimeSpectrum A), trivial⟩⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap K A))
  let : Algebra K Γ(S, ⊤) := SpecScalarTransport.specSectionScalarAlgebra f ⊤
  let e : Γ(S, ⊤) ≃ₐ[K] A :=
    { __ := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      commutes' := fun k => by
        change (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) ≫
          (Scheme.ΓSpecIso (.of A)).hom) k = _
        rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        rfl }
  exact (TranscendenceDimension.schemeTranscendenceDimension_eq_affineSections f ⊤
    (isAffineOpen_top S)).trans (congrArg Cardinal.toNat e.trdeg_eq)

private def projectiveClosureIso {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    (e : X ⟶ Proj (grading K n)) [IsClosedImmersion e] :
    projectiveQuotient (homogeneousIdealOfSheaf e.ker) ≅ X :=
  projectiveIdealSheafIso e.ker ≪≫ (asIso e.toImage).symm

private theorem projectiveClosureIso_structure {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    (e : X ⟶ Proj (grading K n)) [IsClosedImmersion e] :
    (projectiveClosureIso e).hom ≫ e ≫ Has.Core.projectiveSpaceMap K n =
      projectiveStructureMap (quotientGrading (homogeneousIdealOfSheaf e.ker)) := by
  have hInv : inv e.toImage ≫ e = e.imageι := by
    calc
      _ = inv e.toImage ≫ (e.toImage ≫ e.imageι) :=
        congrArg (fun f => inv e.toImage ≫ f) e.toImage_imageι.symm
      _ = _ := IsIso.inv_hom_id_assoc _ _
  calc
    _ = (projectiveIdealSheafIso e.ker).hom ≫ e.imageι ≫ Has.Core.projectiveSpaceMap K n := by
      simp only [projectiveClosureIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
        ← Category.assoc (inv e.toImage), hInv]
    _ = _ := projectiveIdealSheafIso_hom_structure e.ker

private theorem projectiveHilbert_integral {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    {n : ℕ} (e : X ⟶ Proj (grading K n)) [IsClosedImmersion e]
    (p : Polynomial ℚ) (hp : HasHilbertPolynomial (homogeneousIdealOfSheaf e.ker).toIdeal p) :
    TranscendenceDimension.schemeTranscendenceDimension (e ≫ Has.Core.projectiveSpaceMap K n) =
      p.natDegree := by
  let I := homogeneousIdealOfSheaf e.ker
  let R := CoordinateRing K n ⧸ I.toIdeal
  let G := quotientGrading I
  let Q := projectiveQuotient I
  let q := projectiveStructureMap G
  have hI : I = (e (genericPoint X)).asHomogeneousIdeal := homogeneousIdealOfSheaf_ker_eq_genericPoint e
  let : I.toIdeal.IsPrime := hI ▸ inferInstanceAs ((e (genericPoint X)).asHomogeneousIdeal.toIdeal.IsPrime)
  let : IsDomain R := inferInstanceAs (IsDomain (CoordinateRing K n ⧸ I.toIdeal))
  let u : Q ≅ X := projectiveClosureIso e
  have hu : u.hom ≫ e ≫ Has.Core.projectiveSpaceMap K n = q := projectiveClosureIso_structure e
  let : Nonempty Q := ⟨u.inv (genericPoint X)⟩
  let : IsIntegral Q := isIntegral_of_isOpenImmersion u.hom
  let : IsIntegral (Proj G) := inferInstanceAs (IsIntegral Q)
  let x : Q := u.inv (genericPoint X)
  let z (i : Fin (n + 1)) : R := gradedQuotientMap I (MvPolynomial.X i)
  obtain ⟨i, hi⟩ : ∃ i, z i ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    have hs : Ideal.span (Set.range z) ≤ x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact h j
    exact x.not_irrelevant_le ((quotient_irrelevant_le_span_variables I).trans hs)
  let s := z i
  have hs0 : s ≠ 0 := by
    change s ∉ x.asHomogeneousIdeal.toIdeal at hi
    intro h
    exact hi (h.symm ▸ zero_mem _)
  have hX : MvPolynomial.X i ∉ I.toIdeal := by
    intro h
    apply hs0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hs : s ∈ G 1 := (gradedQuotientMap I).map_mem (MvPolynomial.isHomogeneous_X K i)
  let A := HomogeneousLocalization.Away G s
  let : IsDomain (Localization.Away s) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0))
  let : IsDomain A := Function.Injective.isDomain (algebraMap A (Localization.Away s))
    (HomogeneousLocalization.val_injective _)
  let j := Proj.awayι G s hs Nat.zero_lt_one
  have hj : j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
    projectiveStructureMap_away G hs
  have hDim : TranscendenceDimension.schemeTranscendenceDimension (e ≫ Has.Core.projectiveSpaceMap K n) =
      (Algebra.trdeg K A).toNat := by
    rw [← OpenFunctionField.schemeTranscendenceDimension_openImmersion u.hom, hu,
      ← OpenFunctionField.schemeTranscendenceDimension_openImmersion j q, hj]
    exact spec_transcendenceDimension
  have hCone := gradedChart_trdeg_add_one_eq G s hs hs0
  have hFinR : Algebra.trdeg K R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hFinSum : Algebra.trdeg K A + 1 < Cardinal.aleph0 := by rwa [hCone]
  have hFinA : Algebra.trdeg K A < Cardinal.aleph0 :=
    (self_le_add_right (Algebra.trdeg K A) 1).trans_lt hFinSum
  have hN := congrArg Cardinal.toNat hCone
  rw [Cardinal.toNat_add hFinA Cardinal.one_lt_aleph0] at hN
  change (Algebra.trdeg K A).toNat + Cardinal.toNat (↑(1 : ℕ)) = (Algebra.trdeg K R).toNat at hN
  rw [Cardinal.toNat_natCast] at hN
  have hDegree := (hilbertPolynomial_prime_natDegree_add_one_eq_krullDim I i hX p hp).trans
    (OAI.PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg K R)
  have hD : p.natDegree + 1 = (Algebra.trdeg K R).toNat := by exact_mod_cast hDegree
  exact hDim.trans (by omega)

private theorem homogeneousIdealOfSheaf_mono {K : Type} [Field K] {n : ℕ}
    {I J : (Proj (grading K n)).IdealSheafData} (h : I ≤ J) :
    (homogeneousIdealOfSheaf I).toIdeal ≤ (homogeneousIdealOfSheaf J).toIdeal := by
  intro f hf
  apply (homogeneousIdealOfSheaf J).isHomogeneous.mem_iff.mpr
  intro d
  let v := DirectSum.decompose (grading K n) f d
  have hI : v.val ∈ (chartHomogeneousIdeal (projectiveChartIdeal I)).toIdeal :=
    (homogeneousIdealOfSheaf I).isHomogeneous.mem_iff.mp hf d
  change v.val ∈ (chartHomogeneousIdeal (projectiveChartIdeal J)).toIdeal
  rw [mem_chartHomogeneousIdeal _ v.property] at hI ⊢
  intro i
  exact h _ (hI i)

private theorem exists_hilbertPolynomial_homogeneous {K : Type} [Field K] {n : ℕ}
    (I : HomogeneousIdeal (grading K n)) : ∃ p, HasHilbertPolynomial I.toIdeal p := by
  obtain ⟨N, hN⟩ := OAI.PiExponentJets.W22.actualHP_eventually I.toIdeal I.isHomogeneous
  refine ⟨OAI.PiExponentJets.W22.actualHP I.toIdeal I.isHomogeneous, N + 1, fun d hd => ?_⟩
  rw [hilbertFunction_eq_finrank_quotientSection]
  exact hN d (by omega)

theorem classicalProjectiveHilbertDimension : ClassicalProjectiveHilbertDimension where
  integral := projectiveHilbert_integral
  bound := by
    intro K _ X n e _ p hp Z
    let j := reducedSupportι Z
    let z := j ≫ e
    let I := homogeneousIdealOfSheaf e.ker
    let J := homogeneousIdealOfSheaf z.ker
    have hIJ : I.toIdeal ≤ J.toIdeal := homogeneousIdealOfSheaf_mono (j.le_ker_comp e)
    obtain ⟨q, hq⟩ := exists_hilbertPolynomial_homogeneous J
    have hqDim := projectiveHilbert_integral z q hq
    change TranscendenceDimension.schemeTranscendenceDimension
      (j ≫ e ≫ Has.Core.projectiveSpaceMap K n) ≤ p.natDegree
    rw [← Category.assoc, hqDim]
    exact hilbertPolynomial_natDegree_antitone_of_homogeneous hIJ hp hq

#print axioms classicalProjectiveHilbertDimension

end
end MumfordUpstream.CurveProjectiveHilbertFamilies

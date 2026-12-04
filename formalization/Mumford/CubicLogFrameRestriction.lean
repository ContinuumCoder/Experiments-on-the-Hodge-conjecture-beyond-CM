import Mumford.CubicLogWedgeFrame
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

/-! Regular numerators of logarithmic four-forms in the mixed
coordinate frame of an étale affine chart. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 4500000

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Algebra (MvPolynomial (Fin 5) K) A] [Algebra (MvPolynomial (Fin 5) K) B]
  [IsScalarTower K (MvPolynomial (Fin 5) K) A] [IsScalarTower K (MvPolynomial (Fin 5) K) B]
  [IsScalarTower (MvPolynomial (Fin 5) K) A B]
  [Algebra.FormallyEtale (MvPolynomial (Fin 5) K) A] [Algebra.FormallyEtale (MvPolynomial (Fin 5) K) B]

private abbrev chartCoordinate (i : Fin 5) : A :=
  algebraMap (MvPolynomial (Fin 5) K) A (MvPolynomial.X i)

theorem coefficientExteriorMap_coordinateBasis (q : ℕ) (s : Set.powersetCard (Fin 5) q) :
    coefficientExteriorMap K A B q ((etalePolynomialKaehlerBasis (K := K) (A := A)).exteriorPower q s) =
      (etalePolynomialKaehlerBasis (K := K) (A := B)).exteriorPower q s := by
  simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family,coefficientExteriorMap_mk]
  congr 1
  funext i
  simp only [Function.comp_apply,etalePolynomialKaehlerBasis_apply,KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

theorem unitsSMulFourWedge {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (b : Basis (Fin 5) S M) (u : Fin 5 → Sˣ) (i : Fin 5) :
    (b.unitsSMul u).exteriorPower 4 (omittedFourIndex i) =
      (∏ j ∈ Finset.univ.erase i, (u j).val) • b.exteriorPower 4 (omittedFourIndex i) := by
  simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family,omittedFourIndex_embedding]
  have hArgs : ⇑(b.unitsSMul u) ∘ ⇑i.succAboveOrderEmb =
      fun j => (u (i.succAbove j)).val • b (i.succAbove j) := by
    funext j
    rw [Function.comp_apply,Basis.unitsSMul_apply]
    rfl
  rw [hArgs,AlternatingMap.map_smul_univ]
  congr 1
  have hImg : Finset.univ.map (Fin.succAboveOrderEmb i).toEmbedding = Finset.univ.erase i := by
    rw [Finset.map_eq_image]
    change Finset.univ.image i.succAbove = Finset.univ.erase i
    rw [Fin.image_succAbove_univ]
    ext j
    simp
  rw [← hImg,Finset.prod_map]
  rfl

theorem mixedWedgeBasis_omitted_scale (E : Finset (Fin 5)) (i : Fin 5)
    (hE : ∀ j ∈ E, IsUnit (chartCoordinate (K := K) (A := B) j)) :
    etalePolynomialMixedWedgeBasis E hE 4 (omittedFourIndex i) =
      (∏ j ∈ E.erase i, (etalePolynomialLogScale E hE j : B)) •
        (etalePolynomialKaehlerBasis (K := K) (A := B)).exteriorPower 4 (omittedFourIndex i) := by
  rw [etalePolynomialMixedWedgeBasis,unitsSMulFourWedge]
  congr 1
  symm
  apply Finset.prod_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
  intro j hj hn
  have hjE : j ∉ E := fun he => hn (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, he⟩)
  simp [etalePolynomialLogScale,hjE]

theorem mixedWedgeBasis_omitted_clearDenominator (E : Finset (Fin 5)) (i : Fin 5)
    (hE : ∀ j ∈ E, IsUnit (chartCoordinate (K := K) (A := B) j)) :
    (∏ j ∈ E, chartCoordinate (K := K) (A := B) j) •
      etalePolynomialMixedWedgeBasis E hE 4 (omittedFourIndex i) =
    (if i ∈ E then chartCoordinate (K := K) (A := B) i else 1) •
      (etalePolynomialKaehlerBasis (K := K) (A := B)).exteriorPower 4 (omittedFourIndex i) := by
  rw [mixedWedgeBasis_omitted_scale,smul_smul]
  congr 1
  have hUnit : (∏ j ∈ E.erase i, chartCoordinate (K := K) (A := B) j) *
      (∏ j ∈ E.erase i, (etalePolynomialLogScale E hE j : B)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    have h : j ∈ E := Finset.mem_of_mem_erase hj
    rw [etalePolynomialLogScale,dif_pos h, ← (hE j h).unit_spec]
    exact Units.mul_inv (hE j h).unit
  by_cases hi : i ∈ E
  · rw [if_pos hi, ← Finset.mul_prod_erase E _ hi, mul_assoc, hUnit, mul_one]
  · rw [if_neg hi, Finset.erase_eq_of_notMem hi] at *
    exact hUnit

private def numeratorFrame (E : Finset (Fin 5)) (i : Fin 5) : ⋀[A]^4 Ω[A⁄K] :=
  (if i ∈ E then chartCoordinate (K := K) (A := A) i else 1) •
    (etalePolynomialKaehlerBasis (K := K) (A := A)).exteriorPower 4 (omittedFourIndex i)

theorem logNumeratorLattice_span_mixedFour {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial (Fin 5) K) A] [IsScalarTower K (MvPolynomial (Fin 5) K) A]
    [Algebra.Etale (MvPolynomial (Fin 5) K) A] (E : Finset (Fin 5)) :
    logNumeratorLattice (K := K) 4 (etalePolynomialBoundaryProduct (K := K) (A := A) E) =
      Submodule.span A (Set.range (numeratorFrame (K := K) (A := A) E)) := by
  let b : Basis (Fin 5) A Ω[A⁄K] := etalePolynomialKaehlerBasis
  let x := chartCoordinate (K := K) (A := A)
  apply le_antisymm
  · intro w hw
    obtain ⟨c,rfl⟩ := ordinaryFourWedge_exists b w
    have hc := (polynomialEtale_logFour_iff (K := K) (A := A) E c).mp hw
    have hRep (i : Fin 5) : ∃ a : A, c i = a * (if i ∈ E then x i else 1) := by
      by_cases hi : i ∈ E
      · obtain ⟨a,ha⟩ := hc i hi
        exact ⟨a, by simpa [hi,mul_comm a] using ha⟩
      · exact ⟨c i,by simp [hi]⟩
    choose a ha using hRep
    apply Submodule.sum_mem
    intro i _
    rw [ha i, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let c : Fin 5 → A := Pi.single i (if i ∈ E then x i else 1)
    have hc : ordinaryFourWedge b c = numeratorFrame (K := K) (A := A) E i := by
      unfold ordinaryFourWedge
      rw [Finset.sum_eq_single i]
      · simp [c,numeratorFrame,b,x]
      · intro j _ hj
        simp [c,Pi.single_eq_of_ne hj]
      · simp
    rw [← hc]
    apply (polynomialEtale_logFour_iff (K := K) (A := A) E c).mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [c,x,hj]
    · simp [c,Pi.single_eq_of_ne hji]

theorem logNumeratorLattice_map_mixedFour
    [Algebra.Etale (MvPolynomial (Fin 5) K) A]
    (E : Finset (Fin 5)) (hE : ∀ j ∈ E, IsUnit (chartCoordinate (K := K) (A := B) j)) :
    (logNumeratorLattice (K := K) 4 (etalePolynomialBoundaryProduct (K := K) (A := A) E)).map
        (coefficientExteriorMap K A B 4) =
      Submodule.span A (Set.range fun s =>
        (etalePolynomialBoundaryProduct (K := K) (A := B) E) • etalePolynomialMixedWedgeBasis E hE 4 s) := by
  rw [logNumeratorLattice_span_mixedFour, Submodule.map_span]
  congr 1
  ext v
  change v ∈ (coefficientExteriorMap K A B 4) '' Set.range (numeratorFrame (K := K) (A := A) E) ↔ _
  have hMap (i : Fin 5) :
      coefficientExteriorMap K A B 4 (numeratorFrame (K := K) (A := A) E i) =
        (etalePolynomialBoundaryProduct (K := K) (A := B) E) •
          etalePolynomialMixedWedgeBasis E hE 4 (omittedFourIndex i) := by
    rw [numeratorFrame,map_smul, ← algebraMap_smul B, coefficientExteriorMap_coordinateBasis,
      etalePolynomialBoundaryProduct,mixedWedgeBasis_omitted_clearDenominator]
    congr 1
    by_cases hi : i ∈ E
    · simp [hi,chartCoordinate, ← IsScalarTower.algebraMap_apply]
    · simp [hi]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨omittedFourIndex i,(hMap i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := omittedFourIndex_bijective.surjective j
    exact ⟨_,⟨i,rfl⟩,hMap i⟩

#print axioms coefficientExteriorMap_coordinateBasis
#print axioms mixedWedgeBasis_omitted_clearDenominator
#print axioms logNumeratorLattice_map_mixedFour

end
end Mumford.Cubic

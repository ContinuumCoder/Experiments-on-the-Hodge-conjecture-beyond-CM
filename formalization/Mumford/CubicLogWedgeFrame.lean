import Mumford.CubicLogNumeratorLattice
import Mumford.CubicLogBoundaryDivisibility
import Mumford.CubicLogBoundaryRegular
import Mumford.CubicEtaleKaehlerFrame
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.Smooth.Flat

/-! Local exterior-power coordinates for the intrinsic logarithmic
numerator condition in dimension five. -/

namespace Mumford.Cubic

open Module KaehlerDifferential

noncomputable section
set_option maxHeartbeats 4500000

private def singleIndex (j : Fin 5) : Set.powersetCard (Fin 5) 1 :=
  ⟨{j},by simp⟩

def omittedFourIndex (i : Fin 5) : Set.powersetCard (Fin 5) 4 :=
  ⟨Finset.univ.erase i,by simp⟩

theorem omittedFourIndex_bijective : Function.Bijective omittedFourIndex := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    by_contra hij
    have hmem : i ∈ (omittedFourIndex j).val := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
    rw [← h] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Set.powersetCard.card]
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin]
    decide

theorem omittedFourIndex_embedding (i : Fin 5) :
    Set.powersetCard.ofFinEmbEquiv.symm (omittedFourIndex i) = Fin.succAboveOrderEmb i := by
  apply Set.powersetCard.ofFinEmbEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext j
  change j ∈ omittedFourIndex i ↔ j ∈ Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb i)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  change j ∈ (omittedFourIndex i).val ↔ j ∈ Set.range i.succAbove
  simp [omittedFourIndex]

private def volumeIndex : Set.powersetCard (Fin 5) 5 :=
  ⟨Finset.univ,by simp⟩

private theorem singleIndex_disjoint_omitted (i : Fin 5) :
    Disjoint (singleIndex i).val (omittedFourIndex i).val := by
  simp [singleIndex,omittedFourIndex]

private def omittedSign (i : Fin 5) : ℤˣ :=
  (Set.powersetCard.permOfDisjoint (singleIndex_disjoint_omitted i)).sign

private theorem singleIndex_union_omitted (i : Fin 5) :
    (Set.powersetCard.disjUnion (singleIndex_disjoint_omitted i)).val = Finset.univ := by
  ext j
  simp only [Set.powersetCard.coe_disjUnion,Finset.mem_disjUnion,singleIndex,
    omittedFourIndex,Finset.mem_singleton,Finset.mem_erase,Finset.mem_univ,and_true,iff_true]
  exact eq_or_ne j i

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private theorem exteriorBasis_singleton (b : Basis (Fin 5) A Ω[A⁄K]) (j : Fin 5) :
    b.ExteriorAlgebra ({j} : Finset (Fin 5)) = ExteriorAlgebra.ι A (b j) := by
  rw [show ({j} : Finset (Fin 5)) = (singleIndex j).val from rfl,
    ExteriorAlgebra.basis_apply_powersetCard]
  let e := Set.powersetCard.ofFinEmbEquiv.symm (singleIndex j)
  have he : e (0 : Fin 1) = j := by
    have h := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (singleIndex j) (e 0)).mp ⟨0,rfl⟩
    simpa [singleIndex] using h
  rw [ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.ιMulti_apply,List.ofFn_succ,List.ofFn_zero]
  simp [e,he]

theorem wedge_ordinary_four_coordinate (b : Basis (Fin 5) A Ω[A⁄K]) (i j : Fin 5) :
    ExteriorAlgebra.ι A (b j) * (b.exteriorPower 4 (omittedFourIndex i)).val =
      if j = i then (omittedSign i) • (b.exteriorPower 5 volumeIndex).val else 0 := by
  rw [← exteriorBasis_singleton,← ExteriorAlgebra.basis_eq_coe_basis]
  change b.ExteriorAlgebra (singleIndex j).val * b.ExteriorAlgebra (omittedFourIndex i).val = _
  by_cases h : j = i
  · subst j
    rw [if_pos rfl,ExteriorAlgebra.basis_mul_of_disjoint b _ _ (singleIndex_disjoint_omitted i)]
    rw [singleIndex_union_omitted]
    change omittedSign i • b.ExteriorAlgebra volumeIndex.val = _
    rw [ExteriorAlgebra.basis_eq_coe_basis]
  · rw [if_neg h]
    apply ExteriorAlgebra.basis_mul_of_not_disjoint
    rw [Finset.not_disjoint_iff]
    exact ⟨j,Finset.mem_singleton_self _,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩

def ordinaryFourWedge (b : Basis (Fin 5) A Ω[A⁄K]) (c : Fin 5 → A) :=
  ∑ i, c i • b.exteriorPower 4 (omittedFourIndex i)

theorem ordinaryFourWedge_exists (b : Basis (Fin 5) A Ω[A⁄K]) (w : ⋀[A]^4 Ω[A⁄K]) :
    ∃ c : Fin 5 → A, ordinaryFourWedge b c = w := by
  let e := Equiv.ofBijective omittedFourIndex omittedFourIndex_bijective
  let B := (b.exteriorPower 4).reindex e.symm
  refine ⟨fun i => B.repr w i,?_⟩
  simpa [ordinaryFourWedge,B,e] using B.sum_repr w

theorem ordinaryFourWedge_transport_minor (b : Basis (Fin 5) A Ω[A⁄K])
    (v : Fin 5 → Ω[A⁄K]) (i k : Fin 5) :
    let M : Matrix (Fin 5) (Fin 5) A := fun i j => b.coord i (v j)
    (b.exteriorPower 4).repr (exteriorPower.ιMulti A 4 (fun j => v (k.succAbove j)))
        (omittedFourIndex i) = (M.submatrix i.succAbove k.succAbove).det := by
  rw [exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,
    omittedFourIndex_embedding,← Matrix.det_transpose]
  rfl

theorem wedge_ordinary_four_sum (b : Basis (Fin 5) A Ω[A⁄K]) (v c : Fin 5 → A) :
    ExteriorAlgebra.ι A (∑ i, v i • b i) * (ordinaryFourWedge b c).val =
      (∑ i, v i * c i * (((Units.map (Int.castRingHom A).toMonoidHom (omittedSign i)) : Aˣ) : A)) •
        (b.exteriorPower 5 volumeIndex).val := by
  change ExteriorAlgebra.ι A (∑ i, v i • b i) *
    (∑ i, c i • b.exteriorPower 4 (omittedFourIndex i)).val = _
  have hSum : (∑ i, c i • b.exteriorPower 4 (omittedFourIndex i)).val =
      ∑ i, c i • (b.exteriorPower 4 (omittedFourIndex i)).val := by
    simpa using map_sum (⋀[A]^4 Ω[A⁄K]).subtype
      (fun i => c i • b.exteriorPower 4 (omittedFourIndex i)) Finset.univ
  rw [hSum]
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum,Finset.sum_eq_single i]
  · rw [wedge_ordinary_four_coordinate,if_pos rfl,Units.smul_def,← Int.cast_smul_eq_zsmul A]
    simp only [smul_smul,Units.coe_map]
    rw [mul_left_comm (c i) (v i),mul_assoc]
    rfl
  · intro j _ hj
    rw [wedge_ordinary_four_coordinate,if_neg hj,smul_zero,smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem derivation_product_erase {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    [Module A M] [Module K M] [IsScalarTower K A M] (δ : Derivation K A M)
    (x : ι → A) (E : Finset ι) :
    δ (∏ i ∈ E, x i) = ∑ i ∈ E, (∏ j ∈ E.erase i, x j) • δ (x i) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [Finset.prod_insert ha,Derivation.leibniz,ih,Finset.sum_insert ha,
      Finset.erase_insert ha,add_comm]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have hErase : (insert a E).erase i = insert a (E.erase i) := by
      ext j
      simp only [Finset.mem_erase,Finset.mem_insert]
      by_cases h : j = a
      · subst j
        simp [Ne.symm hne]
      · simp [h]
    rw [hErase,Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),mul_smul]

private def omittedUnit (i : Fin 5) : Aˣ :=
  Units.map (Int.castRingHom A).toMonoidHom (omittedSign i)

theorem ordinaryFourWedge_logNumerator_iff (b : Basis (Fin 5) A Ω[A⁄K])
    (E : Finset (Fin 5)) (x c : Fin 5 → A) (hX : ∀ i, D K A (x i) = b i)
    (hRegular : ∀ i ∈ E, ∀ j ∈ E, j ≠ i →
      IsRegular (Ideal.Quotient.mk (Ideal.span ({x i} : Set A)) (x j))) :
    ordinaryFourWedge b c ∈ logNumeratorLattice 4 (∏ i ∈ E, x i) ↔ ∀ i ∈ E, x i ∣ c i := by
  let t := ∏ i ∈ E, x i
  let v (i : Fin 5) := if i ∈ E then (∏ j ∈ E.erase i, x j) else 0
  let d (i : Fin 5) := c i * (omittedUnit (A := A) i).val
  let y := ∑ i ∈ E, (∏ j ∈ E.erase i, x j) * d i
  let B := b.exteriorPower 5
  have hDt : D K A t = ∑ i, v i • b i := by
    change D K A (∏ i ∈ E, x i) = _
    rw [derivation_product_erase]
    calc
      _ = ∑ i ∈ E, v i • b i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [v,hi,hX]
      _ = _ := Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => by simp [v,hi])
  have hW : ExteriorAlgebra.ι A (D K A t) * (ordinaryFourWedge b c).val = y • (B volumeIndex).val := by
    rw [hDt,wedge_ordinary_four_sum]
    congr 1
    calc
      _ = ∑ i ∈ E, v i * c i * (omittedUnit (A := A) i).val :=
        (Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => by simp [v,hi])).symm
      _ = y := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [v,hi,d,mul_assoc]
  have hL : ordinaryFourWedge b c ∈ logNumeratorLattice 4 t ↔ t ∣ y := by
    rw [mem_logNumeratorLattice,hW]
    constructor
    · rintro ⟨w,hw⟩
      have h' : y • B volumeIndex = t • w := Subtype.ext hw
      refine ⟨B.repr w volumeIndex,?_⟩
      have h'' := congrArg (fun z => B.repr z volumeIndex) h'
      simpa [smul_eq_mul] using h''
    · rintro ⟨a,ha⟩
      exact ⟨a • B volumeIndex,by rw [ha,mul_smul]; rfl⟩
  rw [hL,boundaryNumerator_dvd_iff E x d hRegular]
  constructor
  · intro h i hi
    have h' := dvd_mul_of_dvd_left (h i hi) ((omittedUnit (A := A) i)⁻¹).val
    simpa [d,mul_assoc] using h'
  · intro h i hi
    exact dvd_mul_of_dvd_left (h i hi) _

theorem topForm_logNumeratorLattice (b : Basis (Fin 5) A Ω[A⁄K]) (t : A) :
    logNumeratorLattice (K := K) 5 t = ⊤ := by
  have hEmpty (s : Set.powersetCard (Fin 5) 6) : False := by
    have hCard := Finset.card_le_univ s.val
    rw [Set.powersetCard.card_eq s] at hCard
    simpa using hCard
  apply top_unique
  intro v _
  have hZero : logNumeratorMap 5 t v = 0 := by
    apply (b.exteriorPower 6).repr.injective
    ext s
    exact (hEmpty s).elim
  refine ⟨0,?_⟩
  change t • (0 : ⋀[A]^6 Ω[A⁄K]) = logNumeratorMap 5 t v
  rw [smul_zero,hZero]

theorem polynomialEtale_logFour_iff {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra (MvPolynomial (Fin 5) K) A] [IsScalarTower K (MvPolynomial (Fin 5) K) A]
    [Algebra.Etale (MvPolynomial (Fin 5) K) A] (E : Finset (Fin 5)) (c : Fin 5 → A) :
    let x (i : Fin 5) := algebraMap (MvPolynomial (Fin 5) K) A (MvPolynomial.X i)
    ordinaryFourWedge (etalePolynomialKaehlerBasis (K := K) (A := A)) c ∈
      logNumeratorLattice 4 (∏ i ∈ E, x i) ↔ ∀ i ∈ E, x i ∣ c i := by
  apply ordinaryFourWedge_logNumerator_iff
  · intro i
    exact (etalePolynomialKaehlerBasis_apply i).symm
  · intro i _ j _ hji
    exact flatPolynomial_variables_regular_mod hji

#print axioms wedge_ordinary_four_coordinate
#print axioms wedge_ordinary_four_sum
#print axioms ordinaryFourWedge_logNumerator_iff
#print axioms topForm_logNumeratorLattice
#print axioms polynomialEtale_logFour_iff
#print axioms ordinaryFourWedge_transport_minor

end
end Mumford.Cubic

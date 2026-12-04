import Mumford.HermitianInertia
import MumfordUpstream.CyclicPeriodBettiCharacterBound
import MumfordUpstream.CyclicPeriodIntervalHermitianPairing
import MumfordUpstream.CyclicPeriodPrimitiveHermitianSpecialization
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField
import MumfordUpstream.WeightOneRealCoordinates

/-! The Hermitian Gram matrix of a compact primitive curve in its exact
Betti eigencoordinates. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.TopCup.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open scoped Matrix TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range
private abbrev C := compactPeriodVariety b p hp
private abbrev B := compactPeriodBettiH1 b p hp
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ
private abbrev K := PrimitiveDeckField b
private abbrev Cup := compactPeriodCupForm b p hp
private abbrev E := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹

private def cupLeft (y : B b p hp) : B b p hp →ₗ[ℂ] ℂ :=
  Complex.I • (fubiniStudyTopTrace (C b p hp) 0).comp
    ((complexH1TopCup (C b p hp) 0).flip (conjugateBettiH1 (C b p hp) y))

private def cupRight (x : B b p hp) : B b p hp →ₛₗ[starRingEnd ℂ] ℂ :=
  Complex.I • (((fubiniStudyTopTrace (C b p hp) 0).comp
    (complexH1TopCup (C b p hp) 0 x)).comp (conjugateBettiH1 (C b p hp)))

private theorem split_conjugation (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (x : V b p hp ζ hζ) :
    coefficientConjugation _ (compactPrimitiveQuadraticSplit b p hp ζ hζ
      (primitiveDeckFieldEmbedding b z hz) true x) =
      compactPrimitiveQuadraticSplit b p hp ζ hζ (primitiveDeckFieldEmbedding b z hz) false x := by
  let σ := primitiveDeckFieldEmbedding b z hz
  have ht : star (σ (primitiveDeckImaginary b)) = -σ (primitiveDeckImaginary b) := by
    rw [← primitiveDeckFieldEmbedding_star b z hz,
      show star (primitiveDeckImaginary b) = -primitiveDeckImaginary b from
        primitiveDeckImaginary_conjugation b,map_neg]
  simp only [compactPrimitiveQuadraticSplit,ite_true,Bool.false_eq_true,ite_false,
    Mumford.HodgeCircle.coefficientConjugation_smul,map_add,coefficientConjugation_tmul,star_inv₀,
    star_ofNat,star_one]
  change star (primitiveDeckFieldEmbedding b z hz (primitiveDeckImaginary b)) =
    -primitiveDeckFieldEmbedding b z hz (primitiveDeckImaginary b) at ht
  rw [ht,inv_neg]

private theorem split_hermitian (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (x y : V b p hp ζ hζ) :
    let σ := primitiveDeckFieldEmbedding b z hz
    let v := compactPrimitiveQuadraticSplit b p hp ζ hζ σ true
    compactPrimitiveHermitianAtEmbedding b p hp ζ hζ σ (v x) (v y) =
      σ (compactPrimitiveHermitian b p hp ζ hζ x y) := by
  intro σ v
  have ht : σ (primitiveDeckImaginary b) ≠ 0 := by
    intro he
    have hθ := σ.injective (he.trans (map_zero σ).symm)
    have hs := primitiveDeckImaginary_sq b
    rw [hθ] at hs
    cases b <;> norm_num [primitiveDeckImaginarySquare] at hs
  have hP := compactPrimitiveQuadraticSplit_pairing b p hp ζ hζ σ x y
  have hE := compactPrimitiveQuadraticSplit_eigen b p hp ζ hζ σ true x
  change _ = σ (primitiveDeckImaginary b) • v x at hE
  unfold compactPrimitiveHermitianAtEmbedding
  rw [hE,split_conjugation, map_smul,LinearMap.smul_apply,smul_eq_mul,hP]
  field_simp
  ring

private theorem split_betti_character (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (x : V b p hp ζ hζ) :
    J b p hp ζ hζ (compactPrimitiveQuadraticSplit b p hp ζ hζ
      (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv) true x) ∈ E b p hp ζ hζ := by
  let u := compactPrimitiveQuadraticSplit b p hp ζ hζ (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv) true x
  have hd := compactPrimitiveQuadraticSplit_deck b p hp ζ hζ ζ⁻¹ hRoot.inv true x
  change (compactPeriodPrimitiveDeck b p hp ζ hζ).baseChange ℂ u = ζ⁻¹ • u at hd
  have hJ := congrArg (J b p hp ζ hζ) hd
  rw [compactPrimitiveBettiInclusion_deck,map_smul] at hJ
  exact sub_eq_zero.mpr hJ

/-- The embedded Gram matrix on any quadratic-field basis is represented
on the inverse deck character by the actual cup product, with one real
scale and the rational orientation sign. -/
theorem exists_compactPrimitiveGram_betti_coordinates_with_basis
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
    let G := σ.toRingHom.mapMatrix (compactPrimitiveHermitianGram b p hp ζ hζ f)
    ∃ (ε : ℚ), (ε = 1 ∨ ε = -1) ∧ ∃ (r : ℝ), 0 < r ∧
      ∃ g : (Fin 6 → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ,
        (∀ x y, (ε : ℂ) * (star y ⬝ᵥ (G *ᵥ x)) =
          (r : ℂ) * Cup b p hp (g x).val (g y).val) ∧
        ∀ x, (g x).val = ∑ i, x i • J b p hp ζ hζ
          (compactPrimitiveQuadraticSplit b p hp ζ hζ σ true (f i)) := by
  intro σ G
  obtain ⟨ε,hε,r,hr,hForm⟩ := compactPrimitiveHermitianAtEmbedding_positive_cup b p hp ζ hζ ζ⁻¹ hRoot.inv
  let u (i : Fin 6) := compactPrimitiveQuadraticSplit b p hp ζ hζ σ true (f i)
  let v (i : Fin 6) : E b p hp ζ hζ :=
    ⟨J b p hp ζ hζ (u i),split_betti_character b p hp ζ hζ hRoot (f i)⟩
  let g : (Fin 6 → ℂ) →ₗ[ℂ] E b p hp ζ hζ :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a x; simp [smul_smul,Finset.smul_sum,smul_eq_mul] }
  have hv (i j : Fin 6) : (ε : ℂ) * G i j = (r : ℂ) * Cup b p hp (v j).val (v i).val := by
    have he := hForm (u j) (u i) (v j).property
    change (ε : ℂ) * compactPrimitiveHermitianAtEmbedding b p hp ζ hζ σ (u j) (u i) = _ at he
    rw [show compactPrimitiveHermitianAtEmbedding b p hp ζ hζ σ (u j) (u i) =
      σ (compactPrimitiveHermitian b p hp ζ hζ (f j) (f i)) from
        split_hermitian b p hp ζ hζ ζ⁻¹ hRoot.inv _ _] at he
    exact he
  have hg (x : Fin 6 → ℂ) : (g x).val = ∑ i, x i • (v i).val := by
    let j := (E b p hp ζ hζ).subtype
    change j (∑ i, x i • v i) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hLeft (x : Fin 6 → ℂ) (y : B b p hp) :
      Cup b p hp (g x).val y = ∑ j, x j * Cup b p hp (v j).val y := by
    change cupLeft b p hp y (g x).val = _
    rw [hg,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul]
    rfl
  have hRight (x : B b p hp) (y : Fin 6 → ℂ) :
      Cup b p hp x (g y).val = ∑ i, star (y i) * Cup b p hp x (v i).val := by
    change cupRight b p hp x (g y).val = _
    rw [hg,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ,smul_eq_mul]
    rfl
  have hGd : G.det ≠ 0 := by
    rw [← RingHom.map_det σ.toRingHom]
    exact (map_ne_zero σ).mpr (compactPrimitiveHermitianGram_det_ne_zero b p hp ζ hζ f)
  have hMul (x : Fin 6 → ℂ) (i : Fin 6) :
      (ε : ℂ) * (G *ᵥ x) i = (r : ℂ) * Cup b p hp (g x).val (v i).val := by
    rw [Matrix.mulVec,dotProduct,hLeft,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination x j * hv i j
  have hGinj : Function.Injective G.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hGd))
  have hε₀ : (ε : ℂ) ≠ 0 := by rcases hε with he|he <;> simp [he]
  have hginj : Function.Injective g := by
    intro x y hxy
    apply hGinj
    funext i
    apply mul_left_cancel₀ hε₀
    rw [hMul,hMul,hxy]
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let Jc := bettiComplexificationEquiv (C b p hp) 1
  let : FiniteDimensional ℚ ((C b p hp).rationalCohomology 1) := rationalCohomology_finiteDimensional _ _
  let : FiniteDimensional ℂ (B b p hp) := FiniteDimensional.of_surjective Jc.toLinearMap Jc.surjective
  have hDim : Module.finrank ℂ (E b p hp ζ hζ) ≤ 6 :=
    (compactPeriodBetti_primitive_character_rank_bounds b p hp ζ hζ hRoot).1
  have hsix : Module.finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  have hEq : Module.finrank ℂ (Fin 6 → ℂ) = Module.finrank ℂ (E b p hp ζ hζ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hginj) (by rw [hsix]; exact hDim)
  have hSurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp hginj
  let e := LinearEquiv.ofBijective g ⟨hginj,hSurj⟩
  refine ⟨ε,hε,r,hr,e,?_,hg⟩
  intro x y
  change _ = (r : ℂ) * Cup b p hp (g x).val (g y).val
  rw [dotProduct,hRight,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Pi.star_apply] using
    (show (ε : ℂ) * (star (y i) * (G *ᵥ x) i) =
      (r : ℂ) * (star (y i) * Cup b p hp (g x).val (v i).val) by
        linear_combination star (y i) * hMul x i)

/-- Metric comparison in the actual inverse deck eigenspace. -/
theorem exists_compactPrimitiveGram_betti_coordinates
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
    let G := σ.toRingHom.mapMatrix (compactPrimitiveHermitianGram b p hp ζ hζ f)
    ∃ (ε : ℚ), (ε = 1 ∨ ε = -1) ∧ ∃ (r : ℝ), 0 < r ∧
      ∃ g : (Fin 6 → ℂ) ≃ₗ[ℂ] E b p hp ζ hζ,
        ∀ x y, (ε : ℂ) * (star y ⬝ᵥ (G *ᵥ x)) =
          (r : ℂ) * Cup b p hp (g x).val (g y).val := by
  obtain ⟨ε,hε,r,hr,g,h,_⟩ := exists_compactPrimitiveGram_betti_coordinates_with_basis b p hp ζ hζ hRoot f
  exact ⟨ε,hε,r,hr,g,h⟩

/-- The actual compact primitive Gram matrix has signature `(1,5)` at
the inverse character, after its rational orientation sign is chosen. -/
theorem exists_compactPrimitiveGram_definite_subspaces
    (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ)) :
    let σ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
    let G := σ.toRingHom.mapMatrix (compactPrimitiveHermitianGram b p hp ζ hζ f)
    ∃ (ε : ℚ), (ε = 1 ∨ ε = -1) ∧
      ∃ Wpos Wneg : Submodule ℂ (Fin 6 → ℂ),
        Module.finrank ℂ Wpos = 1 ∧ Module.finrank ℂ Wneg = 5 ∧
        (∀ x ∈ Wpos, x ≠ 0 → 0 < (star x ⬝ᵥ (((ε : ℂ) • G) *ᵥ x)).re) ∧
        (∀ x ∈ Wneg, x ≠ 0 → (star x ⬝ᵥ (((ε : ℂ) • G) *ᵥ x)).re < 0) := by
  intro σ G
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  obtain ⟨ε,hε,r,hr,e,hEval⟩ := exists_compactPrimitiveGram_betti_coordinates b p hp ζ hζ hRoot f
  have hSix : Module.finrank ℂ (E b p hp ζ hζ) = 6 := by
    rw [← e.finrank_eq]
    simp
  obtain ⟨hDimPos,hDimNeg⟩ := compactPeriodBetti_inverse_hodge_finranks b p hp ζ hζ hRoot hSix
  let F := (E b p hp ζ hζ).subtype.comp e.toLinearMap
  let Ppos : Submodule ℂ (B b p hp) := (C b p hp).pureBettiSubspace 1 0 ⊓ E b p hp ζ hζ
  let Pneg : Submodule ℂ (B b p hp) := (C b p hp).pureBettiSubspace 0 1 ⊓ E b p hp ζ hζ
  let Wpos := Ppos.comap F
  let Wneg := Pneg.comap F
  have hFi : Function.Injective F := Subtype.val_injective.comp e.injective
  have hFr : F.range = E b p hp ζ hζ := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (e u).property
    · intro hx
      obtain ⟨u,hu⟩ := e.surjective ⟨x,hx⟩
      exact ⟨u,congrArg Subtype.val hu⟩
  have hMap (S : Submodule ℂ (B b p hp)) (hS : S ≤ E b p hp ζ hζ) :
      Module.finrank ℂ (S.comap F) = Module.finrank ℂ S := by
    have hs : (S.comap F).map F = S := Submodule.map_comap_eq_of_le (by rwa [hFr])
    exact (Submodule.equivMapOfInjective F hFi (S.comap F)).finrank_eq.trans
      (congrArg (fun U : Submodule ℂ (B b p hp) => Module.finrank ℂ U) hs)
  have hDpos : Module.finrank ℂ Wpos = 1 := (hMap Ppos inf_le_right).trans hDimPos
  have hDneg : Module.finrank ℂ Wneg = 5 := (hMap Pneg inf_le_right).trans hDimNeg
  have hDiag (x : Fin 6 → ℂ) :
      (star x ⬝ᵥ (((ε : ℂ) • G) *ᵥ x)).re = r * (Cup b p hp (F x) (F x)).re := by
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    have he : (ε : ℂ) * (star x ⬝ᵥ (G *ᵥ x)) = (r : ℂ) * Cup b p hp (F x) (F x) :=
      hEval x x
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hNZ (x : Fin 6 → ℂ) (hx : x ≠ 0) : F x ≠ 0 :=
    fun he => hx (hFi (he.trans (map_zero F).symm))
  refine ⟨ε,hε,Wpos,Wneg,hDpos,hDneg,?_,?_⟩
  · intro x hx hn
    rw [hDiag]
    exact mul_pos hr (compactPeriodCupForm_positive b p hp _ (show F x ∈ Ppos from hx).1 (hNZ x hn))
  · intro x hx hn
    rw [hDiag]
    exact mul_neg_of_pos_of_neg hr
      (compactPeriodCupForm_negative b p hp _ (show F x ∈ Pneg from hx).1 (hNZ x hn))

#print axioms exists_compactPrimitiveGram_betti_coordinates
#print axioms exists_compactPrimitiveGram_betti_coordinates_with_basis
#print axioms exists_compactPrimitiveGram_definite_subspaces

end

end MumfordUpstream.CyclicPeriodCompactCurve

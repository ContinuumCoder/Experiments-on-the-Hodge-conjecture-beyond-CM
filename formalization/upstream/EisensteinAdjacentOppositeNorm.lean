import MumfordUpstream.EisensteinSimpleAdjacentProfile
import MumfordUpstream.EisensteinDoubleBranchNativeNorm
import MumfordUpstream.CyclicPeriodDisjointAdjacentFibre
import MumfordUpstream.EisensteinAdjacentPeriodicNorm
import MumfordUpstream.EisensteinReferenceDiagonal

/-! The phase-independent neighboring products for actual native
cycle classes on a real Eisenstein branch configuration. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Finset Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private abbrev b := CoverType.eisenstein
variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev H := compactPeriodRationalH1 b p hp
private abbrev D := compactPeriodPositiveDeck b p hp
private abbrev ζ := positivePrimitiveDeckRoot b
private theorem hζ : ζ^b.coverDegree = 1 := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev P := compactPeriodCurveIntersection b p hp
private abbrev T (n : ℕ) := singularHomologyPushforward (R := ℚ) (D p hp n) 1
private abbrev s : ℚ := (polarBoxOrientationScale : ℚ)

def compactEisensteinOppositePairing (K : Subfield ℂ) (z : K) (x y : H p hp) : K :=
  (compactPeriodCurveIntersectionForm b p hp).baseChange K
    (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ ((1:K) ⊗ₜ[ℚ] x))
    (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z ((1:K) ⊗ₜ[ℚ] y))

theorem compactEisensteinOppositePairing_neg_right (K : Subfield ℂ) (z : K) (x y : H p hp) :
    compactEisensteinOppositePairing p hp K z x (-y) = -compactEisensteinOppositePairing p hp K z x y := by
  simp [compactEisensteinOppositePairing,TensorProduct.tmul_neg]

private theorem compactEisensteinOppositePairing_weighted (K : Subfield ℂ) (z : K) (hz : z^6 = 1)
    (x y : H p hp) : compactEisensteinOppositePairing p hp K z x y =
      (∑ n : Fin 6, z^n.val * algebraMap ℚ K (P p hp x (T p hp n.val y)))/6 := by
  have hi : (z⁻¹)^b.coverDegree = 1 := by change (z⁻¹)^6 = 1; rw [inv_pow,hz,inv_one]
  unfold compactEisensteinOppositePairing
  rw [show (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z⁻¹ ((1:K) ⊗ₜ[ℚ] x))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z ((1:K) ⊗ₜ[ℚ] y)) = _ from by
        simpa only [inv_inv] using compactPeriodProjectedIntersection_opposite_rational b p hp ζ hζ K z⁻¹ hi x y]
  change (6:K)⁻¹ • ∑ n ∈ range 6, z^n • algebraMap ℚ K (P p hp x (T p hp n y)) = _
  simp only [Algebra.smul_def,div_eq_mul_inv]
  rw [mul_comm]
  congr 1

private theorem T_add (x : H p hp) (n k : ℕ) : T p hp k (T p hp n x) = T p hp (n+k) x := by
  let F := TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  change F.map (D p hp k) (F.map (D p hp n) x) = F.map (D p hp (n+k)) x
  rw [← ConcreteCategory.comp_apply,← F.map_comp]
  exact congrArg (fun d : X p hp ⟶ X p hp => F.map d x) (compactPeriodPositiveDeck_add b p hp n k).symm

private theorem T_period (x : H p hp) (n : ℕ) : T p hp (n+6) x = T p hp n x := by
  have h : D p hp (n+6) = D p hp n := by
    exact (compactPeriodPositiveDeck_mod b p hp (n+6)).trans
      ((congrArg (D p hp) (show (n+6)%6 = n%6 by omega)).trans (compactPeriodPositiveDeck_mod b p hp n).symm)
  exact congrArg (fun d => singularHomologyPushforward (R := ℚ) d 1 x) h

private theorem T_zero (x : H p hp) : T p hp 0 x = x := by
  let I : IncidenceIndex := .inl 0
  have he := compactPeriodPositiveDeck_of_local b p hp I 0
  rw [mul_zero,stabilizerDeck_zero] at he
  have he' : D p hp 0 = 𝟙 (X p hp) := he
  have h : T p hp 0 x = singularHomologyPushforward (R := ℚ) (𝟙 (X p hp)) 1 x :=
    congrArg (fun d : X p hp ⟶ X p hp => singularHomologyPushforward (R := ℚ) d 1 x) he'
  rw [h]
  let F := TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  change F.map (𝟙 (X p hp)) x = x
  rw [F.map_id,ConcreteCategory.id_apply]

private theorem rationalPairing_oppositeDeck (x y : H p hp) (n k : ℕ) (h : n+k = 6) :
    P p hp x (T p hp n y) = -P p hp y (T p hp k x) := by
  have hI : T p hp k (T p hp n y) = y :=
    (T_add p hp y n k).trans ((congrArg (fun m => T p hp m y) h).trans ((T_period p hp y 0).trans (T_zero p hp y)))
  have hEq := compactPeriodCurveIntersection_deck b p hp (ζ^k)
    (by rw [pow_right_comm,hζ,one_pow]) x (T p hp n y)
  change P p hp (T p hp k x) (T p hp k (T p hp n y)) = P p hp x (T p hp n y) at hEq
  rw [hI] at hEq
  exact hEq.symm.trans (compactEisensteinCurveIntersection_swap p hp (T p hp k x) y)

theorem compactEisensteinOppositePairing_swap (K : Subfield ℂ) (z : K) (hz : z^6 = 1)
    (x y : H p hp) :
    compactEisensteinOppositePairing p hp K z x y = -compactEisensteinOppositePairing p hp K z⁻¹ y x := by
  have hi : (z⁻¹)^6 = 1 := by rw [inv_pow,hz,inv_one]
  rw [compactEisensteinOppositePairing_weighted p hp K z hz,
    compactEisensteinOppositePairing_weighted p hp K z⁻¹ hi]
  let L (n : ℕ) := algebraMap ℚ K (P p hp x (T p hp n y))
  let R (n : ℕ) := algebraMap ℚ K (P p hp y (T p hp n x))
  have hL (n k : ℕ) (h : n+k=6) : L n = -R k :=
    (congrArg (algebraMap ℚ K) (rationalPairing_oppositeDeck p hp x y n k h)).trans (map_neg _ _)
  have h0 : L 0 = -R 0 := (hL 0 6 rfl).trans
    (congrArg (fun v => -(algebraMap ℚ K (P p hp y v))) (T_period p hp x 0))
  have hW (a k : ℕ) (he : a+k=6) : (z⁻¹)^k = z^a := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact (congrArg (z^·) (by omega : _ = 6)).trans hz
  change (∑ j : Fin 6, z^j.val*L j.val)/6 = -((∑ j : Fin 6, (z⁻¹)^j.val*R j.val)/6)
  have hW1 : z⁻¹ = z^5 := by simpa using hW 5 1 (by decide)
  norm_num [Fin.sum_univ_succ]
  simp only [← inv_pow]
  rw [hW 4 2 (by decide),hW 3 3 (by decide),hW 2 4 (by decide),hW 1 5 (by decide),hW1,
    h0,hL 1 5 (by decide),hL 2 4 (by decide),hL 3 3 (by decide),hL 4 2 (by decide),hL 5 1 (by decide)]
  ring

private theorem reversed_product {K : Type*} [Field K] (a b c d e : K)
    (hS : a = -c) (hU : d = -b) (hV : e = -c) : a*b = -(d*e) := by
  rw [hS,hU,hV]
  ring

set_option maxHeartbeats 300000 in
theorem compactEisensteinOppositePairing_reversed_product (K : Subfield ℂ) (z : K) (hz : z^6 = 1)
    (x y : H p hp) :
    compactEisensteinOppositePairing p hp K z x y * compactEisensteinOppositePairing p hp K z y x =
      -(compactEisensteinOppositePairing p hp K z y (-x) * compactEisensteinOppositePairing p hp K z⁻¹ y (-x)) := by
  have hU := compactEisensteinOppositePairing_neg_right p hp K z y x
  have hV := compactEisensteinOppositePairing_neg_right p hp K z⁻¹ y x
  have hS := compactEisensteinOppositePairing_swap p hp K z hz x y
  exact reversed_product _ _ _ _ _ hS hU hV

theorem compactEisensteinOppositePairing_mul_deck (K : Subfield ℂ) (z : K) (hz : z^6 = 1)
    (x y : H p hp) (n : ℕ) :
    compactEisensteinOppositePairing p hp K z x y * compactEisensteinOppositePairing p hp K z⁻¹ x y =
    compactEisensteinOppositePairing p hp K z x (T p hp n y) *
      compactEisensteinOppositePairing p hp K z⁻¹ x (T p hp n y) := by
  have hi : (z⁻¹)^6 = 1 := by rw [inv_pow,hz,inv_one]
  simp only [compactEisensteinOppositePairing_weighted p hp K z hz,
    compactEisensteinOppositePairing_weighted p hp K z⁻¹ hi,T_add]
  exact BranchRayIntersection.eisenstein_weighted_product_shift z hz
    (fun k => algebraMap ℚ K (P p hp x (T p hp k y)))
    (fun k => congrArg (fun w => algebraMap ℚ K (P p hp x w)) (T_period p hp y k)) n

section Geometry

variable (i j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
variable (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
variable (a l : TopCat.I ⟶ X p hp)
variable (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
  finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
variable (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
  finiteParameterPoint (p i+(t.down.val : ℂ)*η))

private abbrev E := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)

private theorem at_zero (i : IncidenceIndex) (σ : ℝ) (a : TopCat.I ⟶ X p hp)
    (ha : ∀ t : TopCat.I, E p hp (a t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    E p hp (a 0) = finiteParameterPoint (p i) := (ha 0).trans (congrArg finiteParameterPoint (by simp))

private theorem at_one (i j : IncidenceIndex) (σ : ℝ) (a : TopCat.I ⟶ X p hp)
    (hJ : p i+(σ : ℂ) = p j)
    (ha : ∀ t : TopCat.I, E p hp (a t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    E p hp (a 1) = finiteParameterPoint (p j) := (ha 1).trans (congrArg finiteParameterPoint (by simpa using hJ))

private theorem fixed (i j : IncidenceIndex) (σ : ℝ) (a : TopCat.I ⟶ X p hp)
    (hJ : p i+(σ : ℂ) = p j)
    (ha : ∀ t : TopCat.I, E p hp (a t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    D p hp 2 (a 0) = a 0 ∧ D p hp 2 (a 1) = a 1 :=
  ⟨eisensteinDeck_two_fixes_branch p hp i _ (at_zero p hp i σ a ha),
    eisensteinDeck_two_fixes_branch p hp j _ (at_one p hp i j σ a hJ ha)⟩

include j k σ η hσ hη hJ hK ha hl in
/-- Both opposite-character pairings of two real adjacent intervals
have the product prescribed by the ramification at their common end. -/
theorem compactEisenstein_adjacentOppositePairing_mul (K : Subfield ℂ) (z : K) (hz : z^2-z+1 = 0)
    (h₀ : D p hp 2 (a 0) = a 0) (h₁ : D p hp 2 (a 1) = a 1)
    (hl₀ : D p hp 2 (l 0) = l 0) (hl₁ : D p hp 2 (l 1) = l 1) :
    let A := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (D p hp 2) h₀ h₁)
    let B := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l (D p hp 2) hl₀ hl₁)
    compactEisensteinOppositePairing p hp K z A B * compactEisensteinOppositePairing p hp K z⁻¹ A B =
      if eisensteinBranchSimple i then (algebraMap ℚ K s)^2/4 else (algebraMap ℚ K s)^2/12 := by
  intro A B
  have hz3 : z^3 = -1 := by linear_combination (z+1)*hz
  have hz6 : z^6 = 1 := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,hz3]; norm_num
  have hi6 : (z⁻¹)^6 = 1 := by rw [inv_pow,hz6,inv_one]
  cases i with
  | inr i =>
    obtain ⟨U,hU,hClass,n,h0,h1,h2,h3,h4,h5⟩ :=
      exists_compactEisenstein_simple_adjacent_profile p hp i j k σ η hσ hη hJ hK a l ha hl
    have hNat (n : ℕ) : P p hp A (T p hp n B) = U n := by
      obtain ⟨_,_,k₀,k₁,h⟩ := hClass n
      rw [h,compactPeriodEisenstein_difference_pushforward l n hl₀ hl₁ k₀ k₁]
    simp only [eisensteinBranchSimple,↓reduceIte]
    rw [compactEisensteinOppositePairing_weighted p hp K z hz6,
      compactEisensteinOppositePairing_weighted p hp K z⁻¹ hi6]
    simp only [hNat]
    exact BranchRayIntersection.normalized_simpleBranch_periodic_norm z hz
      (fun n => algebraMap ℚ K (U n)) (fun n => congrArg (algebraMap ℚ K) (hU n))
      n (algebraMap ℚ K s) (by simp [h0,s]) (by simp [h1,s]) (by simp [h2,s])
      (by simp [h3]) (by simp [h4]) (by simp [h5,s])
  | inl i =>
    let I : IncidenceIndex := .inl i
    obtain ⟨n,_,hn⟩ := compactPeriod_branchFiber_deck_transitive b p hp I (l 0) (a 0)
      (at_zero p hp I η l hl) (at_zero p hp I σ a ha)
    let L := l ≫ D p hp n
    have hL (t : TopCat.I) : E p hp (L t) = finiteParameterPoint (p I+(t.down.val : ℂ)*η) :=
      (compactPeriodDeckPoint_projection b p hp _ _ (l t)).trans (hl t)
    obtain ⟨hL₀,hL₁⟩ := fixed p hp I k η L hK hL
    let B' := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) L (D p hp 2) hL₀ hL₁)
    have hB' : T p hp n B = B' := by
      have hD : l ≫ D p hp (n+2) = L ≫ D p hp 2 :=
        (congrArg (l ≫ ·) (compactPeriodPositiveDeck_add b p hp n 2)).trans (Category.assoc _ _ _).symm
      have he (c : TopCat.I ⟶ X p hp) (hc : c = L ≫ D p hp 2)
          (hc₀ : c 0 = L 0) (hc₁ : c 1 = L 1) :
          T p hp n B = ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) L c hc₀ hc₁) →
          T p hp n B = B' := by subst c; exact id
      exact he _ hD (hD.symm ▸ hL₀) (hD.symm ▸ hL₁)
        (compactPeriodEisenstein_difference_pushforward l n hl₀ hl₁ _ _)
    rw [compactEisensteinOppositePairing_mul_deck p hp K z hz6 A B n,hB']
    rw [compactEisensteinOppositePairing_weighted p hp K z hz6,
      compactEisensteinOppositePairing_weighted p hp K z⁻¹ hi6]
    have hz2 : z^2 ≠ 1 := by
      intro h
      have hZ : z = 2 := by linear_combination h-hz
      rw [hZ] at h
      norm_num at h
    have hz2cubed : (z^2)^3 = 1 := by rw [← pow_mul,hz6]
    obtain ⟨U,hClass,hNorm⟩ := exists_compactEisenstein_double_adjacent_pairings_norm p hp K
      (z^2) hz2 hz2cubed i j k σ η hσ hη hJ hK a L hn ha hL
    let V (n : ℕ) := algebraMap ℚ K (P p hp A (T p hp n B'))
    have hOdd (n : ℕ) (hN : Odd n) : V n = 0 := by
      let L' := L ≫ D p hp n
      have hBase (t : TopCat.I) : E p hp (L' t) = finiteParameterPoint (p I+(t.down.val : ℂ)*η) :=
        (compactPeriodDeckPoint_projection b p hp _ _ (L t)).trans (hL t)
      obtain ⟨h'₀,h'₁⟩ := fixed p hp I k η L' hK hBase
      have hEq : L ≫ D p hp (n+2) = L' ≫ D p hp 2 :=
        (congrArg (L ≫ ·) (compactPeriodPositiveDeck_add b p hp n 2)).trans (Category.assoc _ _ _).symm
      have h (d : TopCat.I ⟶ X p hp) (he : d = L' ≫ D p hp 2)
          (he₀ : d 0 = L' 0) (he₁ : d 1 = L' 1)
          (hPush : T p hp n B' = ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) L' d he₀ he₁)) :
          V n = 0 := by
        subst d
        have hZ := compactEisenstein_adjacent_oddDeck_pairing_eq_zero p hp a L i σ η hσ hη ha hL
          hn.symm n hN h₀ h₁ h'₀ h'₁
        change algebraMap ℚ K (P p hp A (T p hp n B')) = 0
        rw [hPush]
        exact (congrArg (algebraMap ℚ K) hZ).trans (map_zero _)
      exact h _ hEq (hEq.symm ▸ h'₀) (hEq.symm ▸ h'₁)
        (compactPeriodEisenstein_difference_pushforward L n hL₀ hL₁ _ _)
    have hEven (n : Fin 3) : V (2*n.val) = algebraMap ℚ K (U n) := by
      obtain ⟨hc₀,hc₁,he₀,he₁,hClass⟩ := hClass n
      have hD (m : ℕ) : stabilizerDeck b p hp I m = D p hp (2*m) :=
        (compactPeriodPositiveDeck_of_local b p hp I m).symm
      have haD : a ≫ stabilizerDeck b p hp I 1 = a ≫ D p hp 2 := congrArg (a ≫ ·) (hD 1)
      have hℓ : L ≫ stabilizerDeck b p hp I n.val = L ≫ D p hp (2*n.val) := congrArg (L ≫ ·) (hD n.val)
      have hk : L ≫ stabilizerDeck b p hp I (n.val+1) = L ≫ D p hp (2*n.val+2) := by
        rw [hD,Nat.mul_add,mul_one]
      have h (c l k : TopCat.I ⟶ X p hp) (hc : c = a ≫ D p hp 2) (hl : l = L ≫ D p hp (2*n.val))
          (hk : k = L ≫ D p hp (2*n.val+2)) (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1)
          (he₀ : k 0 = l 0) (he₁ : k 1 = l 1)
          (hClass : U n = P p hp (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c hc₀ hc₁))
            (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k he₀ he₁))) :
          V (2*n.val) = algebraMap ℚ K (U n) := by
        subst c
        subst l
        subst k
        change algebraMap ℚ K (P p hp A (T p hp (2*n.val) B')) = _
        rw [compactPeriodEisenstein_difference_pushforward L (2*n.val) hL₀ hL₁ he₀ he₁,hClass]
      exact h _ _ _ haD hℓ hk hc₀ hc₁ he₀ he₁ hClass
    change ((∑ j : Fin 6, z^j.val*V j.val)/6)*((∑ j : Fin 6, (z⁻¹)^j.val*V j.val)/6) = _
    rw [BranchRayIntersection.eisenstein_weights_doubleBranch z V _ hOdd hEven,
      BranchRayIntersection.eisenstein_weights_doubleBranch z⁻¹ V _ hOdd hEven,inv_pow]
    exact hNorm

include j k σ η hσ hη hJ hK ha hl in
theorem compactEisenstein_adjacentOppositePairing_mul_classes (K : Subfield ℂ) (z : K) (hz : z^2-z+1 = 0)
    (h₀ : D p hp 2 (a 0) = a 0) (h₁ : D p hp 2 (a 1) = a 1)
    (hl₀ : D p hp 2 (l 0) = l 0) (hl₁ : D p hp 2 (l 1) = l 1)
    (A B : H p hp)
    (hA : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (D p hp 2) h₀ h₁) = A)
    (hB : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l (D p hp 2) hl₀ hl₁) = B) :
    compactEisensteinOppositePairing p hp K z A B * compactEisensteinOppositePairing p hp K z⁻¹ A B =
      if eisensteinBranchSimple i then (algebraMap ℚ K (polarBoxOrientationScale : ℚ))^2/4
        else (algebraMap ℚ K (polarBoxOrientationScale : ℚ))^2/12 := by
  subst A
  subst B
  exact compactEisenstein_adjacentOppositePairing_mul p hp i j k σ η hσ hη hJ hK a l ha hl
    K z hz h₀ h₁ hl₀ hl₁

end Geometry

#print axioms compactEisenstein_adjacentOppositePairing_mul

end

end MumfordUpstream.CyclicPeriodCompactCurve

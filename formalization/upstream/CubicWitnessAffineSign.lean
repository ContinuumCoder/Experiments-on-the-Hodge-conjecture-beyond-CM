import MumfordUpstream.CubicCompactAmbientSignScheme
import MumfordUpstream.CubicNewtonCenterSign
import MumfordUpstream.CubicWitnessFiniteAmbientPoints

/-! The algebraic ambient covering involution restricts to negation of
the genuine fifth affine coordinate on the finite witness chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicProjectiveBaseTransition CubicCompactAffineChart
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.SheafCohomology.Projective SpaceChart.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def normalizedDeck : FibreChartPolynomial →ₐ[chartBase] FibreChartPolynomial :=
  aeval (fun j : FibreIndex => if j.val = 4 then -X j else X j)

private abbrev d := signScales chartBase
private abbrev A := gradedCoordinates chartBase
private abbrev s : MvPolynomial (Fin 5) chartBase := X 0
private abbrev g := coordinateScaleGraded d
private abbrev hs : s ∈ A 1 := X_mem_homogeneousSubmodule_one chartBase 0

private theorem scale_s : g s = s := by
  rw [coordinateScaleGraded_X]
  simp [signScales]

private theorem dehomogenize_deck :
    (dehomogenizeAux chartBase 0).comp g.toRingHom =
      normalizedDeck.toRingHom.comp (dehomogenizeAux chartBase 0) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change dehomogenizeAux chartBase 0 (g (C a)) = normalizedDeck (dehomogenizeAux chartBase 0 (C a))
    rw [coordinateScaleGraded_C, dehomogenizeAux_C]
    exact (normalizedDeck.commutes a).symm
  · intro i
    change dehomogenizeAux chartBase 0 (g (X i)) = normalizedDeck (dehomogenizeAux chartBase 0 (X i))
    rw [coordinateScaleGraded_X, map_mul, dehomogenizeAux_C]
    by_cases hi : i = 0
    · subst i
      simp [signScales, dehomogenizeAux_X_self]
    · rw [dehomogenizeAux_X_ne _ _ hi]
      by_cases hj : i = 4 <;> simp [normalizedDeck, signScales, hj]

private abbrev E : Away A s ≃+* FibreChartPolynomial := chartRingEquiv chartBase 0
private abbrev F : Away A (g s) ≃+* FibreChartPolynomial :=
  (AwayCongr.awayCongr (𝒜 := A) scale_s).trans E

private theorem awayMap_deck :
    F.toRingHom.comp (Away.map g s) = normalizedDeck.toRingHom.comp E.toRingHom := by
  ext p : 1
  obtain ⟨k, t, ht, rfl⟩ := p.mk_surjective _ hs
  change F (Away.map g s (Away.mk A hs k t ht)) = normalizedDeck (E (Away.mk A hs k t ht))
  rw [Away.map_mk]
  unfold F
  rw [RingEquiv.trans_apply, AwayCongr.awayCongr_mk]
  change dehomogenizeAt chartBase 0 (Away.mk A hs k (g t) _) =
    normalizedDeck (dehomogenizeAt chartBase 0 (Away.mk A hs k t ht))
  rw [dehomogenizeAt_mk, dehomogenizeAt_mk]
  exact RingHom.congr_fun dehomogenize_deck t

private theorem pivotInsert (t : MvPolynomial (Fin 5) chartBase) (h : t = s) (ht : t ∈ A 1) :
    Spec.map ((AwayCongr.awayCongr (𝒜 := A) h).trans E).toCommRingCatIso.hom ≫
        Proj.awayι A t ht one_pos =
      Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι A s hs one_pos := by
  subst t
  have he : (AwayCongr.awayCongr (𝒜 := A) (rfl : s = s)).trans E = E := by
    ext p : 1
    rfl
  rw [he]

private theorem normalizedDeck_chart :
    (Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι A s hs one_pos) ≫ chartSign chartBase =
      Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom) ≫
        Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι A s hs one_pos := by
  let p := Proj.awayι A s hs one_pos
  let q := Proj.awayι A (g s) (g.map_mem hs) one_pos
  have h : q ≫ chartSign chartBase = Spec.map (CommRingCat.ofHom (Away.map g s)) ≫ p :=
    Proj.awayι_comp_map g (coordinateScale_irrelevant_le d) one_pos s hs
  have hI : Spec.map F.toCommRingCatIso.hom ≫ q = Spec.map E.toCommRingCatIso.hom ≫ p :=
    pivotInsert _ scale_s _
  change (Spec.map E.toCommRingCatIso.hom ≫ p) ≫ chartSign chartBase =
    Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom) ≫ Spec.map E.toCommRingCatIso.hom ≫ p
  calc
    _ = (Spec.map F.toCommRingCatIso.hom ≫ q) ≫ chartSign chartBase :=
      congrArg (· ≫ chartSign chartBase) hI.symm
    _ = Spec.map F.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (Away.map g s)) ≫ p :=
      (Category.assoc _ _ _).trans (congrArg (Spec.map F.toCommRingCatIso.hom ≫ ·) h)
    _ = _ := by
      simp only [← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun u => Spec.map (CommRingCat.ofHom u) ≫ p) awayMap_deck

private theorem witnessAffinePolynomialEquiv_deck_comm :
    witnessAffinePolynomialEquiv.symm.toRingHom.comp normalizedDeck.toRingHom =
      (deckPolynomial 4).toRingHom.comp witnessAffinePolynomialEquiv.symm.toRingHom := by
  have h : (normalizedDeck.restrictScalars ℂ).comp witnessAffinePolynomialEquiv.toAlgHom =
      witnessAffinePolynomialEquiv.toAlgHom.comp (deckPolynomial 4) := by
    apply MvPolynomial.algHom_ext
    intro j
    change normalizedDeck (witnessAffinePolynomialEquiv (X j)) =
      witnessAffinePolynomialEquiv (deckPolynomial 4 (X j))
    fin_cases j <;>
      simp [normalizedDeck, witnessAffinePolynomialEquiv, witnessAffineIndex, deckPolynomial_X]
  apply RingHom.ext
  intro x
  apply witnessAffinePolynomialEquiv.injective
  change witnessAffinePolynomialEquiv (witnessAffinePolynomialEquiv.symm (normalizedDeck x)) =
    witnessAffinePolynomialEquiv (deckPolynomial 4 (witnessAffinePolynomialEquiv.symm x))
  rw [AlgEquiv.apply_symm_apply, ← show
    normalizedDeck (witnessAffinePolynomialEquiv (witnessAffinePolynomialEquiv.symm x)) =
      witnessAffinePolynomialEquiv (deckPolynomial 4 (witnessAffinePolynomialEquiv.symm x))
    from DFunLike.congr_fun h (witnessAffinePolynomialEquiv.symm x), AlgEquiv.apply_symm_apply]

def witnessFiniteAffineSign : Spec (.of NewtonAmbientRing) ⟶ Spec (.of NewtonAmbientRing) :=
  Spec.map (CommRingCat.ofHom (deckPolynomial 4).toRingHom)

theorem witnessFiniteAffineSign_sq : witnessFiniteAffineSign ≫ witnessFiniteAffineSign = 𝟙 _ := by
  have h : (deckPolynomial 4).toRingHom.comp (deckPolynomial 4).toRingHom = RingHom.id _ :=
    RingHom.ext (deckPolynomial_involutive 4)
  unfold witnessFiniteAffineSign
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact Spec.map_id _

theorem witnessFiniteAffineSign_embedding :
    witnessFiniteAffineSign ≫ witnessFiniteAffineEmbedding =
      witnessFiniteAffineEmbedding ≫ cubicAmbientSign := by
  let q := Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv
  let j := Spec.map E.toCommRingCatIso.hom ≫ Proj.awayι A s hs one_pos
  let b := chartImmersion false
  have he := witnessFiniteAmbientAffineIso_embedding
  change q ≫ compactCubicAmbientOpenAt false = witnessFiniteAffineEmbedding at he
  change q ≫ j ≫ b = witnessFiniteAffineEmbedding at he
  rw [← he]
  have hq : witnessFiniteAffineSign ≫ q =
      q ≫ Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom) := by
    unfold witnessFiniteAffineSign q
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) witnessAffinePolynomialEquiv_deck_comm.symm
  have hN : Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom) ≫ j =
      j ≫ chartSign chartBase := normalizedDeck_chart.symm
  calc
    _ = (witnessFiniteAffineSign ≫ q) ≫ j ≫ b := (Category.assoc _ _ _).symm
    _ = (q ≫ Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom)) ≫ j ≫ b :=
      congrArg (· ≫ j ≫ b) hq
    _ = q ≫ (Spec.map (CommRingCat.ofHom normalizedDeck.toRingHom) ≫ j) ≫ b := by
      simp only [Category.assoc]
    _ = q ≫ (j ≫ chartSign chartBase) ≫ b := congrArg (fun r => q ≫ r ≫ b) hN
    _ = (q ≫ j ≫ b) ≫ cubicAmbientSign := by
      simp only [Category.assoc]
      exact congrArg (fun w => q ≫ j ≫ w) (cubicAmbientSign_chart false).symm

#print axioms witnessFiniteAffineSign_embedding

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient

import MumfordUpstream.GaussianEllipticCompanionHodge
import MumfordUpstream.GaussianAuxiliaryEllipticModels
import MumfordUpstream.AlbaneseH1Product
import MumfordUpstream.WeightOneIsogenyComparison
import MumfordUpstream.ProjectiveCurveH1Degree
import MumfordUpstream.NativeMarkedAuxiliaryWords

/-! Algebraic maps from the original Gaussian elliptic factors to the
specified quadratic companion, with positive generic degrees. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory MonoidalCategory AlgebraicGeometry Module
open Mumford.Betti Mumford.CyclicPeriodField MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM Mumford.QuaternionHodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private abbrev K := PrimitiveDeckField .gaussian
private abbrev C := compactAuxiliaryVariety .E₀

private def auxiliaryCurveBasePoint (c : AuxiliaryCurve) :
    schemeComplexPoints (compactAuxiliaryVariety c).toOver :=
  finitePointInclusion c ⟨(0,0),by cases c <;> simp [coverDegree,radicand]⟩

variable [NumberField K] [NumberField.IsCMField K]

private abbrev Companion (σ : K →ₐ[ℚ] ℂ) :=
  (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ).hodgeStructure

theorem exists_gaussianEllipticCompanionMap_with_rotation (σ : K →ₐ[ℚ] ℂ)
    (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ)) :
    ∃ (t : compactCurve .E₀ ≅ compactCurve .E₀)
      (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (q : C.toOver ⟶ R.abelianVariety.toOver),
      let T := pullback (Over.homMk t.hom ht : C.toOver ⟶ C.toOver) 1
      compactAuxiliaryGenericPoint .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E₀ ∧
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      Function.Injective (pullback q 1) ∧
      ∀ u : K, T (pullback q 1 (R.comparison u)) =
        pullback q 1 (R.comparison (primitiveDeckRoot .gaussian * u)) := by
  obtain ⟨A,a,e,H,_,hH,he,hTypes⟩ := Mumford.AlbaneseH1Product.albanese_h1_realization C
    (auxiliaryCurveBasePoint .E₀)
  let eℂ := e.baseChange ℚ ℂ _ _
  let RA : CMKnownResults.CM.HodgeRealization H :=
    { abelianVariety := A
      comparison := e.symm
      holomorphic := fun x => by
        have h := (hTypes (eℂ.symm x)).1
        change eℂ.symm x ∈ A.h1Holomorphic ↔ eℂ (eℂ.symm x) ∈ H.holomorphic at h
        rw [eℂ.apply_symm_apply] at h
        exact h
      antiholomorphic := fun x => by
        have h := (hTypes (eℂ.symm x)).2
        change eℂ.symm x ∈ A.h1Antiholomorphic ↔ eℂ (eℂ.symm x) ∈ H.antiholomorphic at h
        rw [eℂ.apply_symm_apply] at h
        exact h }
  obtain ⟨t,ht,eK,hξ,hj,hComm,heK⟩ := exists_gaussianEllipticCompanionHodgeEquiv_with_rotation σ hσ H hH
  obtain ⟨f,_,m,_,hm,_,_,_,hf,_,_,_⟩ :=
    Mumford.realized_weightOneHodgeEquiv_isogeny (Companion σ) H R RA eK heK
  let q := a ≫ f
  have hAll (x : R.abelianVariety.variety.rationalCohomology 1) :
      pullback q 1 x = (m : ℚ) • eK (R.comparison.symm x) := by
    have h := DFunLike.congr_fun hf x
    change (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f x = e.symm (eK (R.comparison.symm x)) at h
    have hm₀ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have heF : AbelianVariety.h1Pullback f x = (m : ℚ) • e.symm (eK (R.comparison.symm x)) :=
      (smul_inv_smul₀ hm₀ _).symm.trans (congrArg ((m : ℚ) • ·) h)
    change pullback (a ≫ f) 1 x = _
    rw [← pullback_comp_eval]
    change pullback a 1 (AbelianVariety.h1Pullback f x) = _
    rw [heF,map_smul,← show e.toLinearMap = pullback a 1 from he]
    rw [LinearEquiv.coe_coe,e.apply_symm_apply]
  refine ⟨t,ht,q,hξ,hj,?_,?_⟩
  · intro x y h
    rw [hAll,hAll] at h
    apply R.comparison.symm.injective
    apply eK.injective
    exact smul_right_injective (M := C.rationalCohomology 1)
      (Nat.cast_ne_zero.mpr hm.ne' : (m : ℚ) ≠ 0) h
  · intro u
    have he := DFunLike.congr_fun hComm u
    change pullback (Over.homMk t.hom ht : C.toOver ⟶ C.toOver) 1 (eK u) =
      eK (primitiveDeckRoot .gaussian * u) at he
    rw [hAll,hAll,R.comparison.symm_apply_apply,R.comparison.symm_apply_apply,map_smul,he]

/-- The native elliptic factors used in the Gaussian fivefold. -/
def gaussianEllipticFactor : Fin 2 → Variety :=
  Fin.cases (compactAuxiliaryVariety .E₀) (fun _ => compactAuxiliaryVariety .E_g)

def gaussianEllipticMatchingActions
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g) :
    ∀ i, End (gaussianEllipticFactor i).toOver :=
  Fin.cases (Over.homMk t.hom ht) (fun _ => Over.homMk s.hom hs)

/-- The specified common CM companion is reached from each original
compact Gaussian elliptic factor by a proper map of positive generic
degree. -/
theorem exists_gaussianEllipticCompanionMaps_with_rotations (σ : K →ₐ[ℚ] ℂ)
    (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ)) :
    ∃ (t : compactCurve .E₀ ≅ compactCurve .E₀)
      (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (s : compactCurve .E_g ≅ compactCurve .E_g)
      (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
      (q : ∀ i : Fin 2, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver),
      let d₀ : (gaussianEllipticFactor 0).toOver ⟶ (gaussianEllipticFactor 0).toOver := Over.homMk t.hom ht
      let dg : (gaussianEllipticFactor 1).toOver ⟶ (gaussianEllipticFactor 1).toOver := Over.homMk s.hom hs
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      compactAuxiliaryGenericPoint .E_g ≫ s.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E_g ∧
      (∀ i, IsProper (q i).left) ∧
      (∀ i, (q i).left (genericPoint (gaussianEllipticFactor i).carrier) = genericPoint R.abelianVariety.variety.carrier) ∧
      (∀ i, (q i).left.residueDegree (genericPoint (gaussianEllipticFactor i).carrier) ≠ 0) ∧
      ∀ u : K, (pullback d₀ 1 (pullback (q 0) 1 (R.comparison u)) =
          pullback (q 0) 1 (R.comparison (primitiveDeckRoot .gaussian * u))) ∧
        (pullback dg 1 (pullback (q 1) 1 (R.comparison u)) =
          pullback (q 1) 1 (R.comparison (primitiveDeckRoot .gaussian * u))) := by
  have hR : R.abelianVariety.variety.complexDimension = 1 := by
    have h := R.comparison.finrank_eq
    rw [primitiveDeckField_finrank .gaussian,abelian_h1_finrank] at h
    omega
  obtain ⟨t,ht,q₀,hξ,hj,hq₀,hrot₀⟩ := exists_gaussianEllipticCompanionMap_with_rotation σ hσ R
  obtain ⟨g,s,t',hg,hs,ht',_,hsξ,ht'ξ,hcomp⟩ := exists_compactAuxiliaryEllipticIso_with_rotations
  have htIso : t'.hom = t.hom := by
    let : IsProper (compactStructureMap .E₀) := compactStructureMap_isProper .E₀
    apply ext_of_isDominant_of_isSeparated (compactStructureMap .E₀) _ (compactAuxiliaryGenericPoint .E₀)
    · rw [ht'ξ,hξ]
    · rw [ht',ht]
  rw [htIso] at hcomp
  let g' : (compactAuxiliaryVariety .E_g).toOver ≅ C.toOver := Over.isoMk g hg
  let q₁ := g'.hom ≫ q₀
  have hq₁ : Function.Injective (pullback q₁ 1) := by
    intro x y h
    apply hq₀
    change pullback (g'.hom ≫ q₀) 1 x = pullback (g'.hom ≫ q₀) 1 y at h
    rw [← pullback_comp_eval,← pullback_comp_eval] at h
    let F := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 1
    have hId (z : C.rationalCohomology 1) : pullback (𝟙 C.toOver) 1 z = z := by
      exact ConcreteCategory.congr_hom (F.map_id (Opposite.op C.toOver)) z
    have hCancel (z : C.rationalCohomology 1) :
        pullback g'.inv 1 (pullback g'.hom 1 z) = z := by
      rw [pullback_comp_eval,g'.inv_hom_id,hId]
    exact (hCancel _).symm.trans ((congrArg (pullback g'.inv 1) h).trans (hCancel _))
  let q : ∀ i : Fin 2, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver :=
    Fin.cases q₀ (fun _ => q₁)
  have hClass : R.comparison (1 : K) ≠ 0 := by
    exact fun h => one_ne_zero (R.comparison.injective (h.trans (map_zero R.comparison).symm))
  have hDegree (i : Fin 2) : IsProper (q i).left ∧
      (q i).left (genericPoint (gaussianEllipticFactor i).carrier) = genericPoint R.abelianVariety.variety.carrier ∧
      (q i).left.residueDegree (genericPoint (gaussianEllipticFactor i).carrier) ≠ 0 := by
    fin_cases i
    · exact projectiveCurveMap_degree_ne_zero_of_h1 q₀ (compactAuxiliary_complexDimension .E₀)
        hR (auxiliaryCurveBasePoint .E₀)
        ⟨R.comparison 1,fun h => hClass (hq₀ (h.trans (map_zero (pullback q₀ 1)).symm))⟩
    · exact projectiveCurveMap_degree_ne_zero_of_h1 q₁ (compactAuxiliary_complexDimension .E_g)
        hR (auxiliaryCurveBasePoint .E_g)
        ⟨R.comparison 1,fun h => hClass (hq₁ (h.trans (map_zero (pullback q₁ 1)).symm))⟩
  refine ⟨t,ht,s,hs,q,hj,hsξ,fun i => (hDegree i).1,fun i => (hDegree i).2.1,
    fun i => (hDegree i).2.2,fun u => ⟨hrot₀ u,?_⟩⟩
  let d₀ : C.toOver ⟶ C.toOver := Over.homMk t.hom ht
  let dg : (compactAuxiliaryVariety .E_g).toOver ⟶ (compactAuxiliaryVariety .E_g).toOver :=
    Over.homMk s.hom hs
  have hc : dg ≫ g'.hom = g'.hom ≫ d₀ := Over.OverMorphism.ext hcomp
  change pullback dg 1 (pullback (g'.hom ≫ q₀) 1 (R.comparison u)) =
    pullback (g'.hom ≫ q₀) 1 (R.comparison (primitiveDeckRoot .gaussian * u))
  rw [← pullback_comp_eval g'.hom q₀ 1 (R.comparison u),pullback_comp_eval dg g'.hom,hc,
    ← pullback_comp_eval,hrot₀,pullback_comp_eval]

theorem exists_gaussianEllipticCompanionMaps (σ : K →ₐ[ℚ] ℂ)
    (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ)) :
    ∃ q : ∀ i : Fin 2, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver,
      (∀ i, IsProper (q i).left) ∧
      (∀ i, (q i).left (genericPoint (gaussianEllipticFactor i).carrier) = genericPoint R.abelianVariety.variety.carrier) ∧
      ∀ i, (q i).left.residueDegree (genericPoint (gaussianEllipticFactor i).carrier) ≠ 0 := by
  obtain ⟨_,_,_,_,q,_,_,hp,hg,hd,_⟩ := exists_gaussianEllipticCompanionMaps_with_rotations σ hσ R
  exact ⟨q,hp,hg,hd⟩

/-- The two comparison maps with the original rotations retained. -/
structure GaussianEllipticCompanionData (σ : K →ₐ[ℚ] ℂ)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ)) where
  ordinary : compactCurve .E₀ ≅ compactCurve .E₀
  ordinary_over : ordinary.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀
  quartic : compactCurve .E_g ≅ compactCurve .E_g
  quartic_over : quartic.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g
  map : ∀ i : Fin 2, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver
  ordinary_chart : (ellipticChartInclusion false).left ≫ ordinary.hom =
    Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left
  quartic_generic : compactAuxiliaryGenericPoint .E_g ≫ quartic.hom =
    Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E_g
  proper : ∀ i, IsProper (map i).left
  dominates : ∀ i, (map i).left (genericPoint (gaussianEllipticFactor i).carrier) =
    genericPoint R.abelianVariety.variety.carrier
  positiveDegree : ∀ i, (map i).left.residueDegree (genericPoint (gaussianEllipticFactor i).carrier) ≠ 0
  rotation_pullback : ∀ i u, pullback (gaussianEllipticMatchingActions ordinary ordinary_over quartic quartic_over i) 1
    (pullback (map i) 1 (R.comparison u)) = pullback (map i) 1 (R.comparison (primitiveDeckRoot .gaussian * u))

theorem exists_gaussianEllipticCompanionData (σ : K →ₐ[ℚ] ℂ)
    (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ)) :
    Nonempty (GaussianEllipticCompanionData σ R) := by
  obtain ⟨t,ht,s,hs,q,hj,hξ,hp,hg,hd,hrot⟩ :=
    exists_gaussianEllipticCompanionMaps_with_rotations σ hσ R
  refine ⟨⟨t,ht,s,hs,q,hj,hξ,hp,hg,hd,?_⟩⟩
  intro i u
  fin_cases i
  · exact (hrot u).1
  · exact (hrot u).2

/-- The marked companion coordinates become genuine deck eigenvectors
after pullback along a map intertwining the quadratic action. -/
theorem markedGaussianEllipticPullback_character (σ : K →ₐ[ℚ] ℂ)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ))
    (X : Variety) (q : X.toOver ⟶ R.abelianVariety.toOver) (d : X.toOver ⟶ X.toOver)
    (hRot : ∀ u : K, pullback d 1 (pullback q 1 (R.comparison u)) =
      pullback q 1 (R.comparison (primitiveDeckRoot .gaussian * u))) (i : Fin 2) :
    let v := (pullback q 1).baseChange ℂ
      (markedEllipticEigenvector
        (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ) R σ i)
    (pullback d 1).baseChange ℂ v =
      twoEllipticEmbeddings σ i (primitiveDeckRoot .gaussian) • v := by
  let f := (pullback q 1).comp R.comparison.toLinearMap
  let T := scalarEndomorphism K (primitiveDeckRoot .gaussian) (U := K)
  let τ := twoEllipticEmbeddings σ i
  let v := embeddingVector K τ
  have hComm : (pullback d 1).comp f = f.comp T := LinearMap.ext hRot
  have hLeft : ((pullback d 1).comp f).baseChange ℂ =
      (pullback d 1).baseChange ℂ ∘ₗ f.baseChange ℂ :=
    LinearMap.baseChange_comp f (pullback d 1)
  have hRight : (f.comp T).baseChange ℂ = f.baseChange ℂ ∘ₗ T.baseChange ℂ :=
    LinearMap.baseChange_comp T f
  have h := congrArg (LinearMap.baseChange ℂ) hComm
  rw [hLeft,hRight] at h
  have hv := DFunLike.congr_fun h v
  change (pullback d 1).baseChange ℂ (f.baseChange ℂ v) =
    f.baseChange ℂ (T.baseChange ℂ v) at hv
  rw [show T.baseChange ℂ v = τ (primitiveDeckRoot .gaussian) • v from
      embeddingVector_eigen K _ τ,map_smul] at hv
  have hVec : f.baseChange ℂ v = (pullback q 1).baseChange ℂ
      (markedEllipticEigenvector
        (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ) R σ i) := by
    have hF : f.baseChange ℂ =
        (pullback q 1).baseChange ℂ ∘ₗ R.comparison.toLinearMap.baseChange ℂ :=
      LinearMap.baseChange_comp R.comparison.toLinearMap (pullback q 1)
    rw [hF]
    rfl
  rw [hVec] at hv
  exact hv

/-- Iterating the compact elliptic rotation raises the marked
Betti character to the corresponding power. -/
theorem markedGaussianEllipticPullback_power_character (σ : K →ₐ[ℚ] ℂ)
    (R : CMKnownResults.CM.HodgeRealization (Companion σ))
    (X : Variety) (q : X.toOver ⟶ R.abelianVariety.toOver) (d : End X.toOver)
    (hRot : ∀ u : K, pullback d 1 (pullback q 1 (R.comparison u)) =
      pullback q 1 (R.comparison (primitiveDeckRoot .gaussian * u))) (i : Fin 2) (n : ℕ) :
    let r : End X.toOver := d^n
    let v := (pullback q 1).baseChange ℂ
      (markedEllipticEigenvector
        (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ) R σ i)
    (pullback r 1).baseChange ℂ v =
      (twoEllipticEmbeddings σ i (primitiveDeckRoot .gaussian))^n • v := by
  let v := (pullback q 1).baseChange ℂ
    (markedEllipticEigenvector
      (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ) R σ i)
  let a := twoEllipticEmbeddings σ i (primitiveDeckRoot .gaussian)
  have hEigen : (pullback d 1).baseChange ℂ v = a • v :=
    markedGaussianEllipticPullback_character σ R X q d hRot i
  change (pullback (d^n : End X.toOver) 1).baseChange ℂ v = a^n • v
  induction n with
  | zero =>
    have hId : pullback (𝟙 X.toOver) 1 = LinearMap.id := by
      let F := OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 1
      exact congrArg ModuleCat.Hom.hom (F.map_id (Opposite.op X.toOver))
    rw [pow_zero,End.one_def,hId,LinearMap.baseChange_id,LinearMap.id_apply,pow_zero,one_smul]
  | succ n ih =>
    have hComp : pullback (d^(n+1) : End X.toOver) 1 =
        (pullback d 1).comp (pullback (d^n : End X.toOver) 1) := by
      rw [pow_succ,End.mul_def]
      exact LinearMap.ext (fun x => (pullback_comp_eval d (d^n : End X.toOver) 1 x).symm)
    rw [hComp,LinearMap.baseChange_comp,LinearMap.comp_apply,ih,map_smul,hEigen,smul_smul,pow_succ]

#print axioms exists_gaussianEllipticCompanionMaps
#print axioms exists_gaussianEllipticCompanionData
#print axioms exists_gaussianEllipticCompanionMaps_with_rotations
#print axioms exists_gaussianEllipticCompanionMap_with_rotation
#print axioms markedGaussianEllipticPullback_character
#print axioms markedGaussianEllipticPullback_power_character

end

end MumfordUpstream.GaussianAuxiliaryCurves

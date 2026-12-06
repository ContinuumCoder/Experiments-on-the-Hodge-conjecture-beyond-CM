import Mumford.CubicToricRelaxedPole
import Mumford.CubicToricZeroPoleDirectImage
import Mumford.CubicToricCoefficientLineBundle

/-! The relaxed pole coefficients on the Newton modification recover
ordinary four-form numerators and volume numerators in the centre ideal. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial TopologicalSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev X := witnessNewtonScheme
private abbrev A := NewtonAmbientRing
private abbrev M (h : RayHeight.RayHeight) := RayHeight.witnessToricCoefficientModule h
private abbrev W (a : Fin 29) := openFace (maximalFace a)
private abbrev topRestrict (h : RayHeight.RayHeight) (a : Fin 29) :=
  newtonBaseSectionRestriction h (le_top : W a ≤ ⊤)
private abbrev expOn (h : RayHeight.RayHeight) (a : Fin 29) (s : NewtonBaseSection h (⊤ : X.Opens)) :=
  RayHeight.toricCoefficientSectionExpansion h (maximalFace a) (topRestrict h a s)

private theorem expOn_injective (h : RayHeight.RayHeight) (a : Fin 29) :
    Function.Injective (expOn h a) := by
  intro s t hst
  let C : TopCat.Sheaf AddCommGrpCat X := (SheafOfModules.toSheaf X.ringCatSheaf).obj (M h)
  have hW : (⊤ : X.Opens) ≤ ⨆ b, W b := witnessNewtonMaximalOpens_cover.symm.le
  apply C.eq_of_locally_eq' W ⊤ (fun b => homOfLE (le_top : W b ≤ ⊤)) hW
  intro b
  apply RayHeight.toricCoefficientSectionExpansion_injective h (maximalFace b)
  exact (globalCoefficientExpansion_chart_independent h s b a).trans
    (hst.trans (globalCoefficientExpansion_chart_independent h t a b))

private theorem expOn_base_smul (h : RayHeight.RayHeight) (a : Fin 29)
    (r : A) (x : NewtonBaseSection h (⊤ : X.Opens)) :
    expOn h a (r • x) = (ambientToLaurent r * AddMonoidAlgebra.ofCoeff (expOn h a x)).coeff := by
  let S := maximalFace a
  let f := schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion h) (openFace S)
  have hb : newtonBaseSectionRingMap (openFace S) ≫ (faceSectionRingIso S).hom =
      CommRingCat.ofHom (ambientRingToFace S) := by
    rw [newtonBaseSectionRingMap,faceSectionRingIso_hom,Category.assoc,
      Scheme.Hom.appLE_comp_appLE_assoc,witnessNewtonToAmbient_chart]
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (ambientRingToFace S))).appTop ≫
      (Scheme.ΓSpecIso _).hom = _
    rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  have hc : faceScalarToCommonTorus S ((newtonBaseSectionRingMap (openFace S)) r) = ambientToLaurent r := by
    change rayRingToLaurent S (((newtonBaseSectionRingMap (openFace S)) ≫ (faceSectionRingIso S).hom) r) = _
    rw [hb]
    exact DFunLike.congr_fun (ambientToLaurent_factor S) r
  change RayHeight.toricCoefficientSectionExpansion h S (topRestrict h a (r • x)) = _
  rw [map_smul]
  have he : faceScalarToCommonTorus S (f ((newtonBaseSectionRingMap (openFace S)) r • topRestrict h a x)) =
      ambientToLaurent r * AddMonoidAlgebra.ofCoeff (expOn h a x) := by
    rw [map_smul,smul_eq_mul,map_mul,hc]
    rfl
  exact congrArg AddMonoidAlgebra.coeff he

private def expansion (u : LatticeCharacter) (P : A) : LatticeCharacter →₀ ℂ :=
  (ambientToLaurent (ambientCharacterMonomial u * P)).coeff

private theorem expansion_injective (u : LatticeCharacter) (hu : ∀ i, 0 ≤ u i) :
    Function.Injective (expansion u) := by
  intro P Q h
  have hf := ambientToLaurent_injective (AddMonoidAlgebra.coeff_injective h)
  have hm : ambientCharacterMonomial u ≠ 0 := by
    intro hn
    have h' := ambientToLaurent_characterMonomial u hu
    rw [hn,map_zero] at h'
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa using congrArg (fun f : LaurentRing => f.coeff u) h')
  exact mul_left_cancel₀ hm hf

private noncomputable def globalSectionsLinearEquiv (h : RayHeight.RayHeight)
    (u : LatticeCharacter) (hu : ∀ i, 0 ≤ u i) (J : Submodule A A)
    (hL : ∀ z : J, ∃ x : NewtonBaseSection h (⊤ : X.Opens), expOn h 0 x = expansion u z.val)
    (hR : ∀ x : NewtonBaseSection h (⊤ : X.Opens), ∃ z : J, expOn h 0 x = expansion u z.val) :
    J ≃ₗ[A] NewtonBaseSection h (⊤ : X.Opens) := by
  let f (z : J) := (hL z).choose
  have hf (z : J) : expOn h 0 (f z) = expansion u z.val := (hL z).choose_spec
  refine LinearEquiv.ofBijective { toFun := f, map_add' := ?_, map_smul' := ?_ } ⟨?_,?_⟩
  · intro z y
    apply expOn_injective h 0
    rw [hf]
    change expansion u (z.val + y.val) =
      RayHeight.toricCoefficientSectionExpansion h (maximalFace 0) (topRestrict h 0 (f z + f y))
    rw [map_add,map_add]
    change expansion u (z.val+y.val) = expOn h 0 (f z) + expOn h 0 (f y)
    rw [hf,hf]
    simp [expansion,mul_add]
  · intro r z
    apply expOn_injective h 0
    change expOn h 0 (f (r • z)) = expOn h 0 (r • f z)
    rw [hf,expOn_base_smul,hf]
    change expansion u (r*z.val) = (ambientToLaurent r * AddMonoidAlgebra.ofCoeff (expansion u z.val)).coeff
    rw [expansion,expansion,AddMonoidAlgebra.ofCoeff_coeff,← map_mul]
    exact congrArg (fun P => (ambientToLaurent P).coeff) (mul_left_comm _ _ _)
  · intro z y e
    apply Subtype.ext
    apply expansion_injective u hu
    exact (hf z).symm.trans ((congrArg (expOn h 0) e).trans (hf y))
  · intro x
    obtain ⟨z,hz⟩ := hR x
    exact ⟨z,expOn_injective h 0 ((hf z).trans hz.symm)⟩

private theorem fourBound_nonnegative (k : Fin 6) (i : Fin 5) : 0 ≤ ordinaryCoefficientBound k i := by
  dsimp [ordinaryCoefficientBound]
  split <;> omega

private theorem simplePole_same_support (k : Fin 5) (g : LatticeCharacter →₀ ℂ) :
    (∀ u ∈ g.support, ∀ p, RayHeight.heightThreshold (simplePoleHeight k) p ≤ characterPairing u p) ↔
      (∀ u ∈ g.support, ∀ p, RayHeight.heightThreshold (zeroPoleHeight (fourHeightIndex k)) p ≤ characterPairing u p) := by
  simp only [simplePoleHeight_cast,simplePole_globalCharacter_iff,zeroPoleHeight_cast,zeroPole_globalCharacter_iff]

/-- Clearing the original denominator identifies each global simple-pole
coefficient with an ordinary polynomial on the affine base. -/
def simplePoleSectionLinearEquiv (k : Fin 5) : A ≃ₗ[A] NewtonBaseSection (simplePoleHeight k) (⊤ : X.Opens) := by
  let h := simplePoleHeight k
  let j := fourHeightIndex k
  let u := ordinaryCoefficientBound j
  have hL (z : (⊤ : Submodule A A)) : ∃ x : NewtonBaseSection h (⊤ : X.Opens), expOn h 0 x = expansion u z.val := by
    obtain ⟨x,hx,_⟩ := existsUnique_zeroPoleSectionOfPolynomial j z.val
    have hs := (exists_globalCoefficientWithExpansion_iff (zeroPoleHeight j) (expansion u z.val)).mp ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (exists_globalCoefficientWithExpansion_iff h (expansion u z.val)).mpr
      ((simplePole_same_support k (expansion u z.val)).mpr hs)
    exact ⟨y,hy 0⟩
  have hR (x : NewtonBaseSection h (⊤ : X.Opens)) : ∃ z : (⊤ : Submodule A A), expOn h 0 x = expansion u z.val := by
    have hs := (exists_globalCoefficientWithExpansion_iff h (expOn h 0 x)).mp
      ⟨x,fun a => globalCoefficientExpansion_chart_independent h x a 0⟩
    obtain ⟨y,hy⟩ := (exists_globalCoefficientWithExpansion_iff (zeroPoleHeight j) (expOn h 0 x)).mpr
      ((simplePole_same_support k (expOn h 0 x)).mp hs)
    obtain ⟨P,hP,_⟩ := existsUnique_zeroPoleOrdinaryCoefficient j y
    exact ⟨⟨P,Submodule.mem_top⟩,(hy 0).symm.trans (hP 0)⟩
  exact (Submodule.topEquiv).symm.trans (globalSectionsLinearEquiv h u (fourBound_nonnegative j) ⊤ hL hR)

/-- The top double-pole coefficient lives in the kernel of the constant
coefficient map, the ideal of the Newton centre. -/
def doublePoleSectionLinearEquiv :
    (RingHom.ker (MvPolynomial.constantCoeff (R := ℂ) (σ := Fin 5))) ≃ₗ[A]
      NewtonBaseSection doublePoleHeight (⊤ : X.Opens) := by
  let J := RingHom.ker (MvPolynomial.constantCoeff (R := ℂ) (σ := Fin 5))
  apply globalSectionsLinearEquiv doublePoleHeight (ordinaryCoefficientBound 5) (fourBound_nonnegative 5) J
  · intro z
    have hz : z.val.coeff 0 = 0 := z.property
    obtain ⟨s,hs⟩ := exists_doublePoleSection_of_centreVanishing z.val hz
    exact ⟨s,hs 0⟩
  · intro x
    obtain ⟨P,hP,hx⟩ := exists_doublePoleCentreVanishingNumerator x
    exact ⟨⟨P,hP⟩,hx 0⟩

#print axioms simplePoleSectionLinearEquiv
#print axioms doublePoleSectionLinearEquiv

end
end Mumford.Cubic.Toric

import MumfordUpstream.CubicProjectiveAbsoluteSections
import MumfordUpstream.CubicProjectiveFreeSectionDetection
import MumfordUpstream.CubicProjectiveSimplePoleSections
import MumfordUpstream.CubicAmbientTwistCech
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! The ordinary canonical sheaf on each affine-base model of the compact
ambient scheme. The base differential multiplies the homogeneous fibre
volume and leaves its transition factor unchanged. -/

namespace MumfordUpstream.CubicProjectiveOrdinaryTop

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveAbsoluteSections CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveSimplePoleSections CubicProjectiveSimplePoleOverlaps
open CubicProjectiveExteriorSections CubicProjectiveTopForms CubicRelativeEuler CubicRelativeTwistFrames
open CubicProjectiveFreeSections CubicProjectiveFreeSectionDetection CubicProjectiveOpenTensorSections
open CubicProjectiveTensorUnit CubicProjectiveTensorSectionLinear
open Mumford.ProjectiveTopVolume OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Quotients.FiniteDescent CoordinateExtensions.MvPolynomial
open Set.powersetCard

noncomputable section

set_option maxHeartbeats 1300000

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] sectionAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

private def wedge (A : Type) [CommRing A] [Algebra ℂ A] (δ : Ω[A⁄ℂ]) :
    (⋀[A]^4 Ω[A⁄ℂ]) →ₗ[A] (⋀[A]^5 Ω[A⁄ℂ]) :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti A 5).curryLeft δ)

private theorem wedge_apply {A : Type} [CommRing A] [Algebra ℂ A]
    (δ : Ω[A⁄ℂ]) (w : Fin 4 → Ω[A⁄ℂ]) :
    wedge A δ (exteriorPower.ιMulti A 4 w) = exteriorPower.ιMulti A 5 (Fin.cons δ w) := by
  rw [wedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.curryLeft_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem map_wedge {A B : CommAlgCat.{0} ℂ} (f : A ⟶ B)
    (δ : Ω[A⁄ℂ]) (v : Forms A 4) :
    formsMap f 5 (wedge A δ v) = wedge B (oneFormsMap f δ) (formsMap f 4 v) := by
  have hv : v ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 4)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    rw [wedge_apply,formsMap_mk,formsMap_mk,wedge_apply]
    apply congrArg (exteriorPower.ιMulti B 5)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add,ihx,ihy]
  | smul a x hx ih => simp only [map_smul,formsMap_smul,ih]

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev absoluteTopForms (R : Type) [CommRing R] [Algebra ℂ R] : (relativeProjectiveFour R).Modules :=
  Exterior.ModuleSheaf.exteriorFormsModuleSheaf (chartModelOverComplex R) 5

private abbrev twistedTop (R : Type) [CommRing R] [Algebra ℂ R] :=
  absoluteTopForms R ⊗ relativeTwist R 5

private def chartVolume (F : AbsoluteCoordinateFrames R) (i : Fin 5) : Forms (absoluteChartRing R i) 5 :=
  wedge _ (KaehlerDifferential.D ℂ (absoluteChartRing R i)
    (baseValue R (homogeneousChart R i) F.baseParameter)) (verticalRawVolume (R := R) i)

set_option backward.isDefEq.respectTransparency false in
private theorem chartVolume_transition (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    formsMap (restrictRight (R := R) i k) 5 (chartVolume F k) =
      (↑(transition (R := R) i k)⁻¹ : overlapRing (R := R) i k)^5 •
        formsMap (restrictLeft (R := R) i k) 5 (chartVolume F i) := by
  let A := overlapRing (R := R) i k
  let d := KaehlerDifferential.D ℂ A (baseValue R (relativeOverlap R i k) F.baseParameter)
  let l := restrictLeft (R := R) i k
  let r := restrictRight (R := R) i k
  have hL : oneFormsMap l (KaehlerDifferential.D ℂ (absoluteChartRing R i)
      (baseValue R (homogeneousChart R i) F.baseParameter)) = d :=
    (oneFormsMap_D l _).trans (congrArg (KaehlerDifferential.D ℂ A)
      (baseValue_restrict R F.baseParameter (coordinateOpenOverlap_le_left (R := R) i k)))
  have hR : oneFormsMap r (KaehlerDifferential.D ℂ (absoluteChartRing R k)
      (baseValue R (homogeneousChart R k) F.baseParameter)) = d :=
    (oneFormsMap_D r _).trans (congrArg (KaehlerDifferential.D ℂ A)
      (baseValue_restrict R F.baseParameter (coordinateOpenOverlap_le_right (R := R) i k)))
  have hLeft : formsMap l 4 (verticalRawVolume (R := R) i) =
      coordinateTopForm ℂ (coordLeft (R := R) i k) i :=
    formsMap_coordinateTopForm l (fiberCoordinate R i) i
  have hRight : formsMap r 4 (verticalRawVolume (R := R) k) =
      coordinateTopForm ℂ (coordRight (R := R) i k) k :=
    formsMap_coordinateTopForm r (fiberCoordinate R k) k
  rw [chartVolume,chartVolume,map_wedge r,map_wedge l,hL,hR,hLeft,hRight,verticalVolume_transition F i k,map_smul]

private def localSection (F : AbsoluteCoordinateFrames R) (i : Fin 5) :=
  TensorSections.tensorSection (absoluteTopForms R) (relativeTwist R 5) (homogeneousChart R i)
    (nativeExteriorSection (chartModelOverComplex R) 5 (homogeneousChart R i) (chartVolume F i))
    (relativeTwistFrameSection R i 5)

set_option backward.isDefEq.respectTransparency false in
private theorem localSection_compatible (F : AbsoluteCoordinateFrames R) (i k : Fin 5) :
    (twistedTop R).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op
      (localSection F i) =
    (twistedTop R).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op
      (localSection F k) := by
  let W := relativeOverlap R i k
  let u := transition (R := R) i k
  let hi := coordinateOpenOverlap_le_left (R := R) i k
  let hk := coordinateOpenOverlap_le_right (R := R) i k
  let M := absoluteTopForms R
  let T := relativeTwist R 5
  let a : Γ(relativeProjectiveFour R, W) := (u ^ (-(5 : ℤ))).val
  let b : Γ(relativeProjectiveFour R, W) := (u ^ (5 : ℤ)).val
  let p := nativeExteriorSection (chartModelOverComplex R) 5 (homogeneousChart R i) (chartVolume F i)
  let q := nativeExteriorSection (chartModelOverComplex R) 5 (homogeneousChart R k) (chartVolume F k)
  let v := M.presheaf.map (homOfLE hi).op p
  let v' := M.presheaf.map (homOfLE hk).op q
  let z : Γ(T,W) := T.presheaf.map (homOfLE hi).op (relativeTwistFrameSection R i 5)
  let z' : Γ(T,W) := T.presheaf.map (homOfLE hk).op (relativeTwistFrameSection R k 5)
  have ha : (show overlapRing (R := R) i k from a) = (↑u⁻¹ : overlapRing (R := R) i k)^5 := by
    change (↑(u ^ (-(5 : ℤ))) : overlapRing (R := R) i k) = _
    rw [zpow_neg,zpow_ofNat,← inv_pow,Units.val_pow_eq_pow_val]
  have hv : v' = a • v := by
    change M.presheaf.map (homOfLE hk).op q = a • M.presheaf.map (homOfLE hi).op p
    rw [nativeExteriorSection_restrict,nativeExteriorSection_restrict]
    exact (congrArg (nativeExteriorSection (chartModelOverComplex R) 5 W)
      ((chartVolume_transition F i k).trans
        (congrArg (fun s : overlapRing (R := R) i k => s • _) ha.symm))).trans
      (nativeExteriorSection_smul (chartModelOverComplex R) 5 W a _)
  have hz : z' = b • z := relativeTwistFrameSection_transition R i k 5
  have hab : a * b = 1 := congrArg Units.val
    ((zpow_add u (-(5 : ℤ)) 5).symm.trans (by rw [neg_add_cancel,zpow_zero]))
  let s := TensorSections.tensorSection M T W
  symm
  calc
    _ = s (a • v) (b • z) :=
      (TensorSections.tensorSection_restrict M T hk q (relativeTwistFrameSection R k 5)).trans
        (congrArg₂ s hv hz)
    _ = (a*b) • s v z := TensorSectionBilinear.tensorSection_smul_both M T W a b v z
    _ = _ := by
      rw [hab,one_smul]
      exact (TensorSections.tensorSection_restrict M T hi p (relativeTwistFrameSection R i 5)).symm

/-- The absolute top volume with its degree-five twist glues on the
actual projective coordinate cover over the affine base. -/
theorem exists_topVolume (F : AbsoluteCoordinateFrames R) :
    ∃ g : Line.Bundles.structureModule (relativeProjectiveFour R) ⟶ twistedTop R,
      ∀ i, g.app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R,homogeneousChart R i)) =
        localSection F i :=
  (SectionOverlap.Construction.SectionOverlapGluing.glue (X := relativeProjectiveFour R)
    (twistedTop R) (homogeneousChart R) (relativeChartCover R).exists_mem (relativeOverlap (R := R))
    (coordinateOpenOverlap_le_left (R := R)) (coordinateOpenOverlap_le_right (R := R))
    (coordinateOpenOverlap_eq (R := R)) (localSection F) (localSection_compatible F)).exists

private def topIndex : Set.powersetCard (Fin 5) 5 := ofFinEmbEquiv (OrderEmbedding.ofStrictMono id strictMono_id)

private theorem topIndex_unique (j : Set.powersetCard (Fin 5) 5) : j = topIndex := by
  have h (s : Set.powersetCard (Fin 5) 5) : s.val = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [s.property,Finset.card_univ,Fintype.card_fin])
  exact Subtype.ext ((h j).trans (h topIndex).symm)

private theorem chartVolume_smul_bijective (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    Function.Bijective (fun r : absoluteChartRing R i => r • chartVolume F i) := by
  let A := absoluteChartRing R i
  let B := (F.basis i).exteriorPower 5
  let s : A := (-1)^i.val
  have hss : s*s = 1 := by dsimp [s]; rw [← mul_pow]; simp
  have hV : chartVolume F i = s • B topIndex := by
    change chartVolume F i = s • (F.basis i).exteriorPower 5 topIndex
    rw [chartVolume,verticalRawVolume,coordinateTopForm,map_smul,wedge_apply,
      exteriorPower.basis_apply,topIndex]
    simp only [exteriorPower.ιMulti_family,Equiv.symm_apply_apply]
    apply congrArg (s • ·)
    apply congrArg (exteriorPower.ιMulti A 5)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (F.base i).symm
    · exact (F.vertical i k).symm
  have hcoef (r : A) : B.equivFun (r • chartVolume F i) topIndex = r * s := by
    rw [hV,smul_smul,map_smul,Pi.smul_apply,Module.Basis.equivFun_self]
    simp only [ite_true, smul_eq_mul, mul_one]
  refine ⟨?_,?_⟩
  · intro a b hab
    have hC := congrArg (fun x => B.equivFun x topIndex) hab
    rw [hcoef,hcoef] at hC
    simpa only [mul_assoc,hss,mul_one] using congrArg (· * s) hC
  · intro w
    refine ⟨B.equivFun w topIndex * s,B.equivFun.injective ?_⟩
    funext j
    rw [topIndex_unique j,hcoef,mul_assoc,hss,mul_one]

private noncomputable def globalVolume (F : AbsoluteCoordinateFrames R) := (exists_topVolume F).choose

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem globalVolume_chart_bijective (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    Function.Bijective ((sectionEvaluation (relativeProjectiveFour R) (homogeneousChart R i)).map (globalVolume F)) := by
  let U := homogeneousChart R i
  let A := absoluteChartRing R i
  let G := ((sectionEvaluation (relativeProjectiveFour R) U).map (globalVolume F)).hom
  let D := nativeExteriorSectionLinearMap (chartModelOverComplex R) 5 U
  let T := tensorSectionLinearLeft (absoluteTopForms R) (relativeTwist R 5) U (relativeTwistFrameSection R i 5)
  have hG : G (1 : A) = T (D (chartVolume F i)) := (exists_topVolume F).choose_spec i
  have he (x : A) : G x = T (D (x • chartVolume F i)) := by
    calc
      G x = G (x • (1 : A)) := congrArg G (mul_one x).symm
      _ = _ := by rw [G.map_smul,hG,D.map_smul,T.map_smul]
  change Function.Bijective G
  exact (funext he).symm ▸ (tensorWithRelativeFrame_bijective R (absoluteTopForms R) i 5).comp
    ((nativeAbsoluteChartExteriorSection_bijective F i 5).comp (chartVolume_smul_bijective F i))

set_option backward.isDefEq.respectTransparency false in
private theorem globalVolume_pullback_isIso (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (homogeneousChart R i).ι).map (globalVolume F)) := by
  let U := homogeneousChart R i
  let X := relativeProjectiveFour R
  let f := U.ι
  let O := Line.Bundles.structureModule X
  let eO := (Scheme.Modules.restrictFunctorIsoPullback f).app O ≪≫
    Line.Bundles.structureModulePullbackIso f ≪≫ (Finite.Presentations.freeSingletonUnitIso U.toScheme.ringCatSheaf).symm
  let eN := restrictTensorSectionIso f (absoluteTopForms R) (relativeTwist R 5) ≪≫
    (Iso.refl ((absoluteTopForms R).restrict f) ⊗ᵢ
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := R) i 0 5) ≪≫
    tensorStructureUnitIso ((absoluteTopForms R).restrict f) ≪≫ nativeAbsoluteChartFrame F i 5
  let g := globalVolume F
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback f) g).mp
  refine isIso_of_bijective_top_of_free_frames eO eN _ ?_
  change Function.Bijective (g.val.app (op (f ''ᵁ ⊤)))
  exact (congrArg (fun W : X.Opens => Function.Bijective (g.val.app (op W)))
    U.ι_image_top.symm).mp (globalVolume_chart_bijective F i)

private theorem globalVolume_isIso (F : AbsoluteCoordinateFrames R) : IsIso (globalVolume F) := by
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
  intro x
  obtain ⟨i,hi⟩ := (relativeChartCover R).exists_mem x
  exact ⟨homogeneousChart R i,hi,globalVolume_pullback_isIso F i⟩

/-- On each affine-base model the ordinary absolute canonical sheaf is the
degree-minus-five twist, with the chosen base differential in its frame. -/
def absoluteTopForms_iso (F : AbsoluteCoordinateFrames R) :
    relativeTwist R (-5) ≅ absoluteTopForms R := by
  let N := relativeTwist R (-5)
  let M := absoluteTopForms R
  let T := relativeTwist R 5
  let e := @asIso _ _ _ _ (globalVolume F) (globalVolume_isIso F)
  exact (λ_ N).symm ≪≫ ((TensorSections.monoidalUnitObjIso (relativeProjectiveFour R)) ⊗ᵢ Iso.refl N) ≪≫
    (e ⊗ᵢ Iso.refl N) ≪≫ α_ M T N ≪≫
    (Iso.refl M ⊗ᵢ (BraidedCategory.braiding T N ≪≫
      TwistShiftIso.MvPolynomial.coordinateHyperplanePowerCancellationIso (R := R) (0 : Fin 5) 5)) ≪≫ ρ_ M

theorem absoluteTopForms_cohomology_subsingleton (F : AbsoluteCoordinateFrames R) (q : ℕ) (hq : q < 4) :
    Subsingleton (AffineH.Projective.H (absoluteTopForms R) q) := by
  let e := (AffineH.Projective.zariskiFunctor (relativeProjectiveFour R) q).mapIso (absoluteTopForms_iso F)
  have h := CubicAmbientTwistCech.relativeNegativeTwist_cohomology_subsingleton R 0 (-5) (by decide) q hq
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso e.inv).1 (@Subsingleton.elim _ h _ _)⟩

#print axioms exists_topVolume
#print axioms absoluteTopForms_cohomology_subsingleton

end

end MumfordUpstream.CubicProjectiveOrdinaryTop

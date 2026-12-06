import MumfordUpstream.CubicWitnessMovingRegularModel
import MumfordUpstream.CubicWitnessStrictLiftedSign
import MumfordUpstream.CubicWitnessStrictRegularProjection
import MumfordUpstream.CubicWitnessStrictDimension
import MumfordUpstream.CubicWitnessResidueSheafSequence
import MumfordUpstream.CubicRegularProjectiveResolution

/-! The smooth strict transform is a projective model of the moving
regular cubic at the witness, with the induced covering involution. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAmbientTopology CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev X : Over complexBase := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev j := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev p := (M h₀ h₁ hA hdet D hD).toBase
private abbrev g := witnessStrictSchemeProjection h₀ h₁ hA hdet D hD ≫ compactWitnessSchemeInclusion
private abbrev δ := (witnessCompactModificationInvolution h₀ h₁ hA hdet D hD).global
private abbrev k := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
private abbrev q := cubicWitnessPlaneParameter
private abbrev B := compactAmbientSchemeOver

private theorem strictAmbientProjection :
    (g h₀ h₁ hA hdet D hD).left = j h₀ h₁ hA hdet D hD ≫ p h₀ h₁ hA hdet D hD := by
  exact witnessStrictSchemeProjectionScheme_toAmbient h₀ h₁ hA hdet D hD

private theorem strictSignFactorAmbient {f : (X h₀ h₁ hA hdet D hD).left ⟶ (X h₀ h₁ hA hdet D hD).left}
    (hf : f ≫ j h₀ h₁ hA hdet D hD = j h₀ h₁ hA hdet D hD ≫ δ h₀ h₁ hA hdet D hD) :
    f ≫ (g h₀ h₁ hA hdet D hD).left = (g h₀ h₁ hA hdet D hD).left ≫ cubicAmbientSign := by
  let i := j h₀ h₁ hA hdet D hD
  let m := p h₀ h₁ hA hdet D hD
  let d := δ h₀ h₁ hA hdet D hD
  have hg : (g h₀ h₁ hA hdet D hD).left = i ≫ m := strictAmbientProjection h₀ h₁ hA hdet D hD
  have he : d ≫ m = m ≫ cubicAmbientSign := (witnessCompactModificationInvolution h₀ h₁ hA hdet D hD).global_over
  rw [hg,← Category.assoc,hf,Category.assoc,he,Category.assoc]

theorem exists_witnessStrictSignOver : ∃ f : X h₀ h₁ hA hdet D hD ⟶ X h₀ h₁ hA hdet D hD,
    f ≫ g h₀ h₁ hA hdet D hD = g h₀ h₁ hA hdet D hD ≫ cubicAmbientSignOver := by
  obtain ⟨f,hf⟩ := exists_witnessStrictLiftedSign h₀ h₁ hA hdet D hD
  have ha := strictSignFactorAmbient h₀ h₁ hA hdet D hD hf
  let m := g h₀ h₁ hA hdet D hD
  let σ := X h₀ h₁ hA hdet D hD
  refine ⟨Over.homMk f ?_,Over.OverMorphism.ext ha⟩
  calc
    f ≫ σ.hom = (f ≫ m.left) ≫ B.hom := by rw [Category.assoc,m.w]
    _ = (m.left ≫ cubicAmbientSignOver.left) ≫ B.hom := congrArg (· ≫ B.hom) ha
    _ = σ.hom := by rw [Category.assoc,cubicAmbientSignOver.w,m.w]

variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = Set.range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := movingCubicRegularOver q hJ
private abbrev v := movingCubicRegularInclusion q hJ ≫ cubicFamilyAlgebraicInclusion (coefficients q.rows q.2)
private abbrev t := movingCubicRegularAlgebraicSign q hJ

private theorem movingSign_ambient : t hJ ≫ v hJ = v hJ ≫ cubicAmbientSignOver := by
  rw [v,← Category.assoc,movingCubicRegularAlgebraicSign_comp,Category.assoc,Category.assoc]
  apply congrArg (movingCubicRegularInclusion q hJ ≫ ·)
  exact Over.OverMorphism.ext (cubicDivisorSign_inclusion (coefficients q.rows q.2))

/-- The compact smooth strict transform carries the regular open of
the certified witness with its original algebraic deck action. -/
theorem exists_witnessEquivariantStrictModel (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D) :
    let V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD
      (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm)
    ∃ (e : U hJ ≅ witnessOriginalRegularOver) (d : V.toOver ⟶ V.toOver),
      let u := e.hom ≫ k h₀ h₁ hA hdet D hD
      V.complexDimension = 4 ∧ IsOpenImmersion u.left ∧ u ≫ d = t hJ ≫ u ∧
        e.hom ≫ witnessOriginalRegularInclusion ≫ compactWitnessSchemeInclusion = v hJ := by
  intro V
  obtain ⟨e,he⟩ := exists_witnessMovingRegularIso hJ
  obtain ⟨d,hd⟩ := exists_witnessStrictSignOver h₀ h₁ hA hdet D hD
  let m := g h₀ h₁ hA hdet D hD
  let k₀ := k h₀ h₁ hA hdet D hD
  let u := e.hom ≫ k₀
  have hu : u ≫ m = v hJ := by
    dsimp only [u,m,g,k₀]
    simp only [Category.assoc] at he ⊢
    rw [← Category.assoc (k h₀ h₁ hA hdet D hD),witnessOriginalRegularInStrict_toOriginal]
    exact he
  let : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion (e.hom.left ≫ k₀.left))
  have hEq : (u ≫ d) ≫ m = (t hJ ≫ u) ≫ m := by
    calc
      (u ≫ d) ≫ m = (u ≫ m) ≫ cubicAmbientSignOver :=
        (Category.assoc u d m).trans ((congrArg (u ≫ ·) hd).trans (Category.assoc u m cubicAmbientSignOver).symm)
      _ = t hJ ≫ v hJ := (congrArg (· ≫ cubicAmbientSignOver) hu).trans (movingSign_ambient hJ).symm
      _ = (t hJ ≫ u) ≫ m := by rw [Category.assoc,hu]
  have hU : u.left.opensRange = m.left ⁻¹ᵁ witnessModelOutside := by
    change (e.hom.left ≫ k₀.left).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso,witnessOriginalRegularInStrict_opensRange]
    exact congrArg (· ⁻¹ᵁ witnessModelOutside) (strictAmbientProjection h₀ h₁ hA hdet D hD).symm
  have hRange : Set.range (u ≫ d).left ⊆ Set.range u.left := by
    rintro _ ⟨x,rfl⟩
    rw [← Scheme.Hom.coe_opensRange,hU]
    have hx : (t hJ ≫ u).left x ∈ u.left.opensRange := by
      have hx' : (t hJ ≫ u).left x ∈ Set.range u.left := ⟨(t hJ).left x,rfl⟩
      exact Eq.mp (congrArg (fun W : Set _ => (t hJ ≫ u).left x ∈ W)
        (Scheme.Hom.coe_opensRange u.left).symm) hx'
    rw [hU] at hx
    change m.left ((u ≫ d).left x) ∈ witnessModelOutside
    have heq : m.left ((u ≫ d).left x) = m.left ((t hJ ≫ u).left x) :=
      congrArg (fun a => a.left x) hEq
    exact heq.symm ▸ hx
  let a := IsOpenImmersion.lift u.left (u ≫ d).left hRange
  have ha : a ≫ u.left = (u ≫ d).left := IsOpenImmersion.lift_fac _ _ _
  have hm : u.left ≫ m.left = (v hJ).left := congrArg Over.Hom.left hu
  let : Mono (u.left ≫ m.left) := hm.symm ▸ inferInstanceAs (Mono ((movingCubicRegularInclusion q hJ).left ≫
    (cubicFamilyAlgebraicInclusion (coefficients q.rows q.2)).left))
  have hat : a = (t hJ).left := by
    apply (cancel_mono (u.left ≫ m.left)).mp
    rw [← Category.assoc,ha]
    exact (congrArg Over.Hom.left hEq).trans (Category.assoc _ _ _)
  refine ⟨e,d,witnessStrictProjectiveVariety_complexDimension h₀ h₁ hA hdet D hD _,inferInstance,?_,he⟩
  exact Over.OverMorphism.ext (ha.symm.trans (congrArg (· ≫ u.left) hat))

#print axioms exists_witnessEquivariantStrictModel

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

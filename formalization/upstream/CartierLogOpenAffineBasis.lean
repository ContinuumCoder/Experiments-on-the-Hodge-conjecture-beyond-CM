import MumfordUpstream.CartierLogOpenAffineSections
import MumfordUpstream.CartierLogDifferentialBasis
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv

/-! An actual open base change of a regular principal Cartier ideal
admits a basis of common affine numerator charts. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open CubicProjectiveAbsoluteCharts
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000
set_option maxRecDepth 10000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} {C : Y.left.IdealSheafData} {D : X.left.IdealSheafData}
  (f : X ⟶ Y) [IsOpenImmersion f.left] [Smooth X.hom]

private abbrev Adj (Z : Over complexBase) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)

private abbrev K {Z : Over complexBase} {E : Scheme.{0}} (c : E ⟶ Z.left) (q : ℕ) :=
  kernel (conormalWedgePresheaf Z c q)

private abbrev imageAtOpen (V : X.left.affineOpens) : Y.left.affineOpens :=
  ⟨f.left ''ᵁ V.1, V.2.image_of_isOpenImmersion f.left⟩

/-- A specified regular equation on the affine image gives the common
numerator chart with that same equation. -/
def ofPrincipalImage (hD : D = C.comap f.left)
    (V : X.left.affineOpens) (t : Γ(Y.left,(imageAtOpen f V).1)) (ht : IsRegular t)
    (hC : C.ideal (imageAtOpen f V) = Ideal.span {t}) {n : ℕ}
    (b : Basis (Fin n) Γ(Y.left,(imageAtOpen f V).1) Ω[Γ(Y.left,(imageAtOpen f V).1)⁄ℂ])
    (hK : ∀ q, Function.Bijective (((Adj Y).unit.app (K C.subschemeι q)).app (op (imageAtOpen f V).1)))
    (hΩ : ∀ q, Function.Bijective (CubicProjectiveExteriorSections.nativeExteriorSection Y q (imageAtOpen f V).1)) :
    CartierLogOpenAffineChart (C := C) (D := D) f := by
  let U := imageAtOpen f V
  let e := logOpenImageAlgEquiv f V.1
  let e' := (f.left.appIso V.1).commRingCatIsoToRingEquiv
  have he : ∀ z : Γ(Y.left,U.1), e z = e' z := fun _ => rfl
  have ht' : IsRegular (e t) := he t ▸ regular_ringEquiv e' t ht
  have hI : D.ideal V = Ideal.span {e t} := by
    rw [hD,C.ideal_comap_of_isOpenImmersion f.left V]
    change (C.ideal U).comap e'.symm = _
    rw [hC, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton, he,RingEquiv.symm_symm]
  let B := CommAlgCat.of ℂ Γ(X.left,V.1)
  let A' := CommAlgCat.of ℂ Γ(Y.left,U.1)
  let b' : Basis (Fin n) B Ω[B⁄ℂ] := transportKaehlerBasis (A := B) (B := A') e.symm b
  let : Module.Free Γ(X.left,V.1) Ω[Γ(X.left,V.1)⁄ℂ] := Module.Free.of_basis b'
  let : Algebra.Smooth ℂ Γ(X.left,V.1) := affineFromSpec_ringSmooth X V.2
  let W := affineLogChart_of_freeDifferentials X D V (e t) ht' hI
  refine ⟨V,t,ht,ht',?_,W.conormal_principal,hK,W.unit_bijective,hΩ⟩
  change RingHom.ker (C.subschemeι.app U.1).hom = _
  rw [← Scheme.Hom.ker_apply C.subschemeι U, Scheme.IdealSheafData.ker_subschemeι]
  exact hC

private theorem exists_chart_over_open (hD : D = C.comap f.left)
    (V : X.left.affineOpens) (A : AffineLogDifferentialChart Y C) (hV : f.left ''ᵁ V.1 = A.U.1) :
    ∃ W : CartierLogOpenAffineChart (C := C) (D := D) f, W.key = V := by
  let U := imageAtOpen f V
  have hU : U = A.U := Subtype.ext hV
  have hData : ∃ t : Γ(Y.left,U.1), IsRegular t ∧ C.ideal U = Ideal.span {t} ∧
      ∃ n : ℕ, Nonempty (Basis (Fin n) Γ(Y.left,U.1) Ω[Γ(Y.left,U.1)⁄ℂ]) := by
    rw [hU]
    exact ⟨A.t,A.regular,A.principal,A.frameSize,⟨A.frame⟩⟩
  obtain ⟨t,ht,hC,n,⟨b⟩⟩ := hData
  have hK (q : ℕ) : Function.Bijective (((Adj Y).unit.app (K C.subschemeι q)).app (op U.1)) := by
    rw [hU]
    exact A.unit_bijective q
  have hΩ (q : ℕ) : Function.Bijective (CubicProjectiveExteriorSections.nativeExteriorSection Y q U.1) := by
    rw [hU]
    exact ordinaryFrame_bijective A q
  exact ⟨ofPrincipalImage f hD V t ht hC b hK hΩ,rfl⟩

theorem isBasis_of_comap [Smooth Y.hom] (hD : D = C.comap f.left)
    (hC : ∀ y : Y.left, ∃ U : Y.left.affineOpens, y ∈ U.1 ∧
      ∃ t : Γ(Y.left,U.1), IsRegular t ∧ C.ideal U = Ideal.span {t}) :
    Opens.IsBasis (Set.range (fun U : CartierLogOpenAffineChart (C := C) (D := D) f => U.key.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  have hB := affineLogDifferentialChart_isBasis Y C hC
  have hx' : f.left x ∈ f.left ''ᵁ U := ⟨x,hx,rfl⟩
  obtain ⟨_,⟨A,rfl⟩,hA,hAU⟩ := Opens.isBasis_iff_nbhd.mp hB hx'
  have hAR : A.U.1 ≤ f.left.opensRange := hAU.trans (f.left.image_le_opensRange U)
  let V₀ := f.left ⁻¹ᵁ A.U.1
  have hV₀ : f.left ''ᵁ V₀ = A.U.1 := by
    rw [show V₀ = f.left ⁻¹ᵁ A.U.1 from rfl, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hAR]
  have hVa : IsAffineOpen V₀ := (f.left.isAffineOpen_iff_of_isOpenImmersion).mp (hV₀ ▸ A.U.2)
  let V : X.left.affineOpens := ⟨V₀,hVa⟩
  obtain ⟨W,hW⟩ := exists_chart_over_open f hD V A hV₀
  refine ⟨V₀,⟨W,congrArg Subtype.val hW⟩,hA,?_⟩
  have hPre := Scheme.Hom.preimage_mono (f := f.left) hAU
  rwa [Scheme.Hom.preimage_image_eq f.left U] at hPre

#print axioms isBasis_of_comap
#print axioms ofPrincipalImage

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart

import MumfordUpstream.CartierRegularNumeratorInclusion
import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.CartierLogNumeratorTransport

/-! The normalized logarithmic section comparison on an actual
affine open of an open immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

attribute [local instance] sectionAlgebra

private abbrev Adj (X : Over complexBase) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)

private abbrev K {X : Over complexBase} {E : Scheme.{0}} (c : E ⟶ X.left) (q : ℕ) :=
  kernel (conormalWedgePresheaf X c q)

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} {C : Y.left.IdealSheafData} {D : X.left.IdealSheafData}
  (f : X ⟶ Y) [IsOpenImmersion f.left]

abbrev logOpenImageAlgEquiv (U : X.left.Opens) :
    Γ(Y.left, f.left ''ᵁ U) ≃ₐ[ℂ] Γ(X.left,U) :=
  Open.ExteriorPresheaf.openImageSectionAlgEquiv f U

/-- An affine chart of the source with the regular principal equations
written through the actual isomorphism of the two rings of sections. -/
structure CartierLogOpenAffineChart where
  key : X.left.affineOpens
  eqn : Γ(Y.left, f.left ''ᵁ key.1)
  sourceRegular : IsRegular eqn
  targetRegular : IsRegular (logOpenImageAlgEquiv f key.1 eqn)
  sourceIdeal : conormalIdeal Y C.subschemeι (op (f.left ''ᵁ key.1)) = Ideal.span {eqn}
  targetIdeal : conormalIdeal X D.subschemeι (op key.1) = Ideal.span {logOpenImageAlgEquiv f key.1 eqn}
  sourceKernel : ∀ q, Function.Bijective (((Adj Y).unit.app (K C.subschemeι q)).app (op (f.left ''ᵁ key.1)))
  targetKernel : ∀ q, Function.Bijective (((Adj X).unit.app (K D.subschemeι q)).app (op key.1))
  sourceForms : ∀ q, Function.Bijective (nativeExteriorSection Y q (f.left ''ᵁ key.1))

namespace CartierLogOpenAffineChart

variable {f} (U : CartierLogOpenAffineChart (C := C) (D := D) f)
  (hC : Inv C.subschemeι) (hD : Inv D.subschemeι)

abbrev imageAffine : Y.left.affineOpens :=
  ⟨f.left ''ᵁ U.key.1, U.key.2.image_of_isOpenImmersion f.left⟩

private abbrev R := Scheme.Modules.restrictFunctor f.left
private abbrev M (q : ℕ) := cartierLogModule Y C.subschemeι q hC
private abbrev N (q : ℕ) := cartierLogModule X D.subschemeι q hD
private abbrev e := logOpenImageAlgEquiv f U.key.1
private abbrev t := U.eqn

def sourceNumerator (q : ℕ) :
    logNumeratorLattice (K := ℂ) q (t U) ≃ₗ[Γ(Y.left,U.imageAffine.1)] Γ(M hC q,U.imageAffine.1) :=
  LinearEquiv.ofBijective
    (cartierLogAffineSectionFromNumeratorLinear Y C.subschemeι q U.imageAffine
      U.eqn U.sourceIdeal U.sourceRegular hC)
    (cartierLogAffineSectionFromNumerator_bijective Y C.subschemeι q U.imageAffine
      U.eqn U.sourceIdeal U.sourceRegular hC (U.sourceKernel q))

def targetNumerator (q : ℕ) :
    logNumeratorLattice (K := ℂ) q (e U (t U)) ≃ₗ[Γ(X.left,U.key.1)] Γ(N hD q,U.key.1) :=
  LinearEquiv.ofBijective
    (cartierLogAffineSectionFromNumeratorLinear X D.subschemeι q U.key
      (e U (t U)) U.targetIdeal U.targetRegular hD)
    (cartierLogAffineSectionFromNumerator_bijective X D.subschemeι q U.key
      (e U (t U)) U.targetIdeal U.targetRegular hD (U.targetKernel q))

def restrictSections (q : ℕ) :
    Γ((R (f := f)).obj (M hC q),U.key.1) ≃ₗ[Γ(X.left,U.key.1)] Γ(N hD q,U.key.1) where
  toEquiv := (U.sourceNumerator hC q).symm.toEquiv.trans
    ((logNumeratorEquivOfAlgEquiv (e U) q (t U)).toEquiv.trans (U.targetNumerator hD q).toEquiv)
  map_add' x y := by
    change U.targetNumerator hD q (logNumeratorEquivOfAlgEquiv (e U) q (t U)
        ((U.sourceNumerator hC q).symm (x + y))) = _
    simp only [map_add]
    rfl
  map_smul' a x := by
    change U.targetNumerator hD q (logNumeratorEquivOfAlgEquiv (e U) q (t U)
        ((U.sourceNumerator hC q).symm ((f.left.appIso U.key.1).inv a •
          (show Γ(M hC q,U.imageAffine.1) from x)))) = _
    rw [map_smul, logNumeratorEquivOfAlgEquiv_smul, map_smul]
    have ha : e U ((f.left.appIso U.key.1).inv a) = a :=
      ConcreteCategory.congr_hom (f.left.appIso U.key.1).inv_hom_id a
    rw [ha]
    rfl

theorem restrictSections_numerator (q : ℕ) (w : logNumeratorLattice (K := ℂ) q (t U)) :
    U.restrictSections hC hD q (U.sourceNumerator hC q w) =
      U.targetNumerator hD q (logNumeratorEquivOfAlgEquiv (e U) q (t U) w) := by
  change U.targetNumerator hD q (logNumeratorEquivOfAlgEquiv (e U) q (t U)
      ((U.sourceNumerator hC q).symm (U.sourceNumerator hC q w))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- This chart comparison preserves the inclusion of ordinary forms. -/
theorem restrictSections_regular (q : ℕ) (x : Γ((R (f := f)).obj (exteriorModuleSheaf Y q),U.key.1)) :
    U.restrictSections hC hD q
        (((R (f := f)).map (regularToCartierLogModule Y C.subschemeι q hC)).val.app (op U.key.1) x) =
      (regularToCartierLogModule X D.subschemeι q hD).val.app (op U.key.1)
        ((Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom.val.app (op U.key.1) x) := by
  obtain ⟨w, hw⟩ := (U.sourceForms q).surjective x
  subst x
  have hs := regularToCartierLogModule_affineNumerator Y C.subschemeι q U.imageAffine
    (t U) U.sourceIdeal U.sourceRegular hC w
  have ht := regularToCartierLogModule_affineNumerator X D.subschemeι q U.key
    (e U (t U)) U.targetIdeal U.targetRegular hD (exteriorFormsEquivOfAlgEquiv (e U) q w)
  have he := nativeExteriorSection_openImmersion f q U.key.1 w
  change (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom.val.app (op U.key.1)
      (nativeExteriorSection Y q U.imageAffine.1 w) =
    nativeExteriorSection X q U.key.1 (exteriorFormsEquivOfAlgEquiv (e U) q w) at he
  change (regularToCartierLogModule Y C.subschemeι q hC).val.app (op U.imageAffine.1)
      (nativeExteriorSection Y q U.imageAffine.1 w) =
    U.sourceNumerator hC q (regularLogNumerator q (t U) w) at hs
  change (regularToCartierLogModule X D.subschemeι q hD).val.app (op U.key.1)
      (nativeExteriorSection X q U.key.1 (exteriorFormsEquivOfAlgEquiv (e U) q w)) =
    U.targetNumerator hD q (regularLogNumerator q (e U (t U)) (exteriorFormsEquivOfAlgEquiv (e U) q w)) at ht
  change U.restrictSections hC hD q
      ((regularToCartierLogModule Y C.subschemeι q hC).val.app (op U.imageAffine.1)
        (nativeExteriorSection Y q U.imageAffine.1 w)) = _
  rw [hs, restrictSections_numerator, logNumeratorEquivOfAlgEquiv_regular, he, ht]

#print axioms restrictSections_regular
#print axioms restrictSections_numerator

end CartierLogOpenAffineChart
end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

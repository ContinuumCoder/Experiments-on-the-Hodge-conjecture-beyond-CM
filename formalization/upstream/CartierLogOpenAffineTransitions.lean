import MumfordUpstream.CartierLogOpenAffineSections

/-! The normalized Cartier comparison commutes with restriction of
the topology, using the same change of principal generator on both sides. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} {C : Y.left.IdealSheafData} {D : X.left.IdealSheafData}
  {f : X ⟶ Y} [IsOpenImmersion f.left]
  (U V : CartierLogOpenAffineChart (C := C) (D := D) f)
  (h : V.key.1 ≤ U.key.1)

abbrev imageLE : V.imageAffine.1 ≤ U.imageAffine.1 :=
  Set.image_mono h

private abbrev p := (homOfLE (imageLE U V h)).op
private abbrev r := (homOfLE h).op
private abbrev t := U.eqn
private abbrev s := V.eqn
private abbrev a := logOpenImageAlgEquiv f U.key.1
private abbrev b := logOpenImageAlgEquiv f V.key.1

theorem equationTransition : ∃ u : Γ(Y.left,V.imageAffine.1)ˣ,
    sectionRestriction Y (p U V h) (t U) = (u : Γ(Y.left,V.imageAffine.1)) * s V := by
  have hI : C.ideal U.imageAffine = Ideal.span {t U} := by
    exact (congrArg (fun I : Y.left.IdealSheafData => I.ideal U.imageAffine)
      (Scheme.IdealSheafData.ker_subschemeι C)).symm.trans
      ((Scheme.Hom.ker_apply C.subschemeι U.imageAffine).trans U.sourceIdeal)
  have hJ : C.ideal V.imageAffine = Ideal.span {s V} := by
    exact (congrArg (fun I : Y.left.IdealSheafData => I.ideal V.imageAffine)
      (Scheme.IdealSheafData.ker_subschemeι C)).symm.trans
      ((Scheme.Hom.ker_apply C.subschemeι V.imageAffine).trans V.sourceIdeal)
  have hT : C.ideal V.imageAffine = Ideal.span {sectionRestriction Y (p U V h) (t U)} := by
    rw [← C.map_ideal (imageLE U V h), hI, Ideal.map_span, Set.image_singleton]
    rfl
  exact unit_mul_of_equal_regularPrincipal V.sourceRegular (hT.symm.trans hJ)

private theorem ring_square :
    (b V).toAlgHom.comp (sectionRestriction Y (p U V h)) =
      (sectionRestriction X (r U V h)).comp (a U).toAlgHom :=
  Open.ExteriorPresheaf.openImageSectionAlgHom_naturality f (r U V h)

private theorem numerator_square (q : ℕ) (w : exteriorForms Y q (op U.imageAffine.1)) :
    exteriorFormsEquivOfAlgEquiv (b V) q (sectionCoefficientExterior Y (p U V h) q w) =
      sectionCoefficientExterior X (r U V h) q (exteriorFormsEquivOfAlgEquiv (a U) q w) := by
  rw [sectionCoefficientExterior_eq,sectionCoefficientExterior_eq]
  change formsMap (CommAlgCat.ofHom (b V).toAlgHom) q
      (formsMap (CommAlgCat.ofHom (sectionRestriction Y (p U V h))) q w) =
    formsMap (CommAlgCat.ofHom (sectionRestriction X (r U V h))) q
      (formsMap (CommAlgCat.ofHom (a U).toAlgHom) q w)
  rw [← formsMap_comp, ← formsMap_comp]
  exact congrArg (fun φ => formsMap (CommAlgCat.ofHom φ) q w) (ring_square U V h)

set_option maxHeartbeats 5500000 in
theorem restrictSections_restrict (hC : Inv C.subschemeι) (hD : Inv D.subschemeι) (q : ℕ)
    (x : Γ((cartierLogModule Y C.subschemeι q hC).restrict f.left,U.key.1)) :
    V.restrictSections hC hD q
        (((cartierLogModule Y C.subschemeι q hC).restrict f.left).val.map (r U V h) x) =
      (cartierLogModule X D.subschemeι q hD).val.map (r U V h) (U.restrictSections hC hD q x) := by
  let A := Γ(Y.left,U.imageAffine.1)
  let B := Γ(Y.left,V.imageAffine.1)
  let A' := Γ(X.left,U.key.1)
  let B' := Γ(X.left,V.key.1)
  let p' := p U V h
  let r' := r U V h
  let : Algebra A B := (sectionRestriction Y p').toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Y p').commutes z).symm)
  let : Algebra A' B' := (sectionRestriction X r').toRingHom.toAlgebra
  let : IsScalarTower ℂ A' B' := IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction X r').commutes z).symm)
  obtain ⟨w,hw⟩ := (U.sourceNumerator hC q).surjective
    (show Γ(cartierLogModule Y C.subschemeι q hC,U.imageAffine.1) from x)
  have hx : x = U.sourceNumerator hC q w := hw.symm
  obtain ⟨u,hu⟩ := equationTransition U V h
  obtain ⟨v,hv⟩ := exists_scaled_logNumerator q u hu
    (logNumeratorRestriction (K := ℂ) (B := B) q (t U) w)
  let u' : B'ˣ := Units.map (b V).toMonoidHom u
  have hu' : sectionRestriction X r' (a U (t U)) = (u' : B') * b V (s V) := by
    have hs := congrArg (fun g : A →ₐ[ℂ] B' => g (t U)) (ring_square U V h)
    change b V (sectionRestriction Y p' (t U)) = sectionRestriction X r' (a U (t U)) at hs
    rw [← hs,hu,map_mul]
    rfl
  let w' := logNumeratorEquivOfAlgEquiv (a U) q (t U) w
  let v' := logNumeratorEquivOfAlgEquiv (b V) q (s V) v
  have hv' : (logNumeratorRestriction (K := ℂ) (B := B') q (a U (t U)) w').val =
      (u' : B') • v'.val := by
    change coefficientExteriorMap ℂ A' B' q (exteriorFormsEquivOfAlgEquiv (a U) q w.val) =
      (b V (u : B)) • exteriorFormsEquivOfAlgEquiv (b V) q v.val
    have H := congrArg (exteriorFormsEquivOfAlgEquiv (b V) q) hv
    change exteriorFormsEquivOfAlgEquiv (b V) q (coefficientExteriorMap ℂ A B q w.val) =
      exteriorFormsEquivOfAlgEquiv (b V) q ((u : B) • v.val) at H
    rw [← sectionCoefficientExterior_eq Y p' q] at H
    rw [← sectionCoefficientExterior_eq X r' q, ← numerator_square U V h q, H]
    exact formsMap_smul (CommAlgCat.ofHom (b V).toAlgHom) q (u : B) v.val
  have hY := cartierLogAffineSectionFromNumerator_restrict Y C.subschemeι q U.imageAffine V.imageAffine
    (imageLE U V h) (t U) (s V) u U.sourceIdeal U.sourceRegular V.sourceIdeal V.sourceRegular hC hu w v hv
  have hX := cartierLogAffineSectionFromNumerator_restrict X D.subschemeι q U.key V.key
    h (a U (t U)) (b V (s V)) u' U.targetIdeal U.targetRegular V.targetIdeal V.targetRegular hD hu' w' v' hv'
  change (cartierLogModule Y C.subschemeι q hC).val.map p' (U.sourceNumerator hC q w) =
    V.sourceNumerator hC q v at hY
  change (cartierLogModule X D.subschemeι q hD).val.map r' (U.targetNumerator hD q w') =
    V.targetNumerator hD q v' at hX
  rw [hx]
  change V.restrictSections hC hD q
      ((cartierLogModule Y C.subschemeι q hC).val.map p' (U.sourceNumerator hC q w)) = _
  rw [hY, restrictSections_numerator, restrictSections_numerator]
  exact hX.symm

#print axioms restrictSections_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart

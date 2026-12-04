import MumfordUpstream.CubicWitnessExceptionalCartier
import MumfordUpstream.AlgebraicAffineCartierSections
import MumfordUpstream.AlgebraicAffineLogSheafificationUnit
import MumfordUpstream.AlgebraicCartierLogOpenRestriction
import MumfordUpstream.ClosedSubschemeOffOpen
import Mumford.CubicNewtonBoundaryNumeratorLinear

/-! The zero-pole log sheaves use the actual reduced exceptional
divisor on the Newton modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite TopologicalSpace KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev X := witnessNewtonScheme
private abbrev I := newtonExceptionalIdeal
private abbrev Z := Over.mk (witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
private abbrev eChart (k : Fin 29) := affineDivisorSchemeInclusion P (chartExceptionalEquation k)

private theorem chartExceptionalRegular (k : Fin 29) : IsRegular (chartExceptionalEquation k) :=
  isRegular_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i))

/-- The actual reduced exceptional Newton divisor is Cartier on
the maximal affine chart cover. -/
theorem newtonExceptionalHasRegularPrincipalImageIdeals :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals I.subschemeι := by
  intro x
  obtain ⟨a,y,hy⟩ := polynomialNewtonChart_covers x
  let f := witnessNewtonPolynomialChart a
  let t := chartExceptionalEquation a
  have ht : IsRegular t := chartExceptionalRegular a
  obtain ⟨U,hU,s,hs,hK⟩ := affineDivisorSchemeInclusion_regularPrincipal P t ht y
  have hE : (I.comap f).ideal U = Ideal.span {s} := by
    change RingHom.ker ((affineDivisorSchemeInclusion P t).app U.1).hom = Ideal.span {s} at hK
    rw [← Scheme.Hom.ker_apply] at hK
    rw [newtonExceptionalIdeal_polynomialChart a]
    exact hK
  obtain ⟨V,hV,g,hg,hI⟩ := regularPrincipalIdeal_transport_openImmersion I f U hU s hs hE
  refine ⟨V,hy ▸ hV,g,hg,?_⟩
  change RingHom.ker (I.subschemeι.app V.1).hom = Ideal.span {g}
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
  exact hI

/-- Invertibility of the exceptional Newton ideal, independent of
the strict equation and its normal frame. -/
theorem newtonExceptionalIdeal_isInvertible :
    Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι) := by
  classical
  let L := Cartier.IdealBundle.Cycles.cartierIdealLineBundle _
    newtonExceptionalHasRegularPrincipalImageIdeals
  choose U hU frame using L.locallyTrivial
  refine ⟨X,U,top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hU x⟩),?_⟩
  intro x
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app L.sheaf) ≪≫ Classical.choice (frame x)⟩

/-- Native global Cartier log forms with poles only on the reduced
exceptional divisor of the Newton modification. -/
def newtonExceptionalLogForms (q : ℕ) : X.Modules :=
  cartierLogModule Z I.subschemeι q newtonExceptionalIdeal_isInvertible

/-- The actual polynomial quotient and the actual exceptional
immersion form the Cartesian square over the given Newton chart. -/
theorem newtonExceptionalPolynomialChartPullback (k : Fin 29) :
    ∃ u : Spec (.of (hypersurfaceRing (chartExceptionalEquation k))) ⟶ I.subscheme,
      IsPullback (eChart k) u (witnessNewtonPolynomialChart k) I.subschemeι := by
  let p := witnessNewtonPolynomialChart k
  let j := I.subschemeι
  let h := eChart k
  let : IsClosedImmersion h := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let q := pullback.fst p j
  have hK : h.ker = q.ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
    exact (newtonExceptionalIdeal_polynomialChart k).symm
  let e := closedImmersionsIso_of_sameKernel h q hK
  have he : e.hom ≫ q = h := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let u := e.hom ≫ pullback.snd p j
  refine ⟨u,(IsPullback.of_hasPullback p j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_⟩
  · change q ≫ 𝟙 _ = e.inv ≫ h
    rw [Category.comp_id, ← he, e.inv_hom_id_assoc]
  · change pullback.snd p j ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd p j
    rw [Category.comp_id, e.inv_hom_id_assoc]
  · change p ≫ 𝟙 _ = 𝟙 _ ≫ p
    simp
  · change j ≫ 𝟙 _ = 𝟙 _ ≫ j
    simp

private theorem cartierLogModule_congrStructure {Y E : Scheme.{0}} (c : E ⟶ Y)
    {f g : Y ⟶ complexBase} (H : f = g) (q : ℕ)
    (h : Invertible.Scheme.Modules.IsInvertible
      (SchemeIdealModule.BundleCycles.schemeIdealModule c)) :
    cartierLogModule (Over.mk f) c q h = cartierLogModule (Over.mk g) c q h := by
  subst g
  rfl

/-- The restriction of the actual global Newton logarithmic module
is the native affine Cartier module for its exceptional equation. -/
def newtonExceptionalLogFormsPolynomialIso (k : Fin 29) (q : ℕ) :
    (newtonExceptionalLogForms q).restrict (witnessNewtonPolynomialChart k) ≅
      affineCartierLogModule P q (chartExceptionalEquation k) (chartExceptionalRegular k) := by
  let p := witnessNewtonPolynomialChart k
  let u := (newtonExceptionalPolynomialChartPullback k).choose
  have hBase : p ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ P)) := by
    change witnessNewtonPolynomialChart k ≫
      witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) = _
    rw [← Category.assoc, witnessNewtonPolynomialChart_structure]
  have e := cartierLogModuleOpenRestrictionIso Z I.subschemeι p (eChart k) u
    (newtonExceptionalPolynomialChartPullback k).choose_spec q newtonExceptionalIdeal_isInvertible
    (affineDivisorSchemeInclusion_invertible P _ (chartExceptionalRegular k))
  exact e ≪≫ eqToIso (cartierLogModule_congrStructure (eChart k) hBase q _)

private def newtonExceptionalLogFormsPolynomialSectionsIso (k : Fin 29) (q : ℕ) :
    Γ(newtonExceptionalLogForms q, openFace (maximalFace k)) ≅
      Γ(affineCartierLogModule P q (chartExceptionalEquation k) (chartExceptionalRegular k), ⊤) := by
  let f := witnessNewtonPolynomialChart k
  let N := newtonExceptionalLogForms q
  have hU : f ''ᵁ (⊤ : (Spec (CommRingCat.of P)).Opens) = openFace (maximalFace k) := by
    let e := Scheme.Spec.mapIso (actualNewtonChartPolynomialEquiv k).toCommRingCatIso.op
    rw [Scheme.Hom.image_top_eq_opensRange]
    change (e.hom ≫ witnessNewtonFaceOpen (maximalFace k)).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  let e := N.restrictAppIso f ⊤ ≪≫ N.presheaf.mapIso (eqToIso hU.symm).op
  let F := SheafOfModules.evaluation (Spec (CommRingCat.of P)).ringCatSheaf (op ⊤)
  let G := forget₂ (ModuleCat Γ(Spec (CommRingCat.of P), ⊤)) AddCommGrpCat
  exact e.symm ≪≫ G.mapIso (F.mapIso (newtonExceptionalLogFormsPolynomialIso k q))

attribute [local instance] newtonPolynomialCoefficientModule

/-- The five degree-four zero-pole coefficients are the sections
of the actual global Cartier log module on each maximal Newton open. -/
def newtonZeroPoleFourSectionsEquiv (k : Fin 29) :
    faceFourCoefficientSections (maximalFace k) ≃+
      Γ(newtonExceptionalLogForms 4, openFace (maximalFace k)) := by
  let : Module.Free P Ω[P⁄ℂ] := Module.Free.of_basis (mvPolynomialBasis ℂ (Fin 5))
  exact (fourCoefficientSectionLinearEquivBoundaryNumerator k).toAddEquiv.trans
    ((affineLogNumeratorSectionEquiv P 4 (chartExceptionalEquation k) (chartExceptionalRegular k)).toAddEquiv.trans
      (newtonExceptionalLogFormsPolynomialSectionsIso k 4).symm.addCommGroupIsoToAddEquiv)

/-- The degree-five zero-pole coefficient is the section of the
actual global Cartier log module on each maximal Newton open. -/
def newtonZeroPoleTopSectionsEquiv (k : Fin 29) :
    faceTopCoefficientSections (maximalFace k) ≃+
      Γ(newtonExceptionalLogForms 5, openFace (maximalFace k)) := by
  let : Module.Free P Ω[P⁄ℂ] := Module.Free.of_basis (mvPolynomialBasis ℂ (Fin 5))
  exact (topCoefficientSectionLinearEquivBoundaryNumerator k).toAddEquiv.trans
    ((affineLogNumeratorSectionEquiv P 5 (chartExceptionalEquation k) (chartExceptionalRegular k)).toAddEquiv.trans
      (newtonExceptionalLogFormsPolynomialSectionsIso k 5).symm.addCommGroupIsoToAddEquiv)

#print axioms newtonExceptionalHasRegularPrincipalImageIdeals
#print axioms newtonExceptionalLogForms
#print axioms newtonExceptionalLogFormsPolynomialIso
#print axioms newtonZeroPoleFourSectionsEquiv
#print axioms newtonZeroPoleTopSectionsEquiv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

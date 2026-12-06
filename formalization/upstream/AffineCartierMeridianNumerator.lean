import MumfordUpstream.AffineLogMeridianNormalization
import MumfordUpstream.AnalyticExteriorChartEvaluation

/-! Transport of the actual affine meridian numerator from the
coordinate ring to sections of the scheme's exterior module. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

attribute [local instance] sectionAlgebra

variable (A : Type) [CommRing A] [Algebra ℂ A]

theorem affineTopLogNumeratorEquiv_meridian (g : A) :
    (affineTopLogNumeratorEquiv A 1 g) (nativeLogMeridian (affineTopEquation A g)) =
      nativeLogMeridian g := by
  let R := Γ((affineComplexScheme A).left,⊤)
  let e := affineTopSectionAlgEquiv A
  have he : e (affineTopEquation A g) = g := e.apply_symm_apply g
  apply Subtype.ext
  have hE : ((affineTopLogNumeratorEquiv A 1 g) (nativeLogMeridian (affineTopEquation A g))).val =
      formsMap (CommAlgCat.ofHom e.toAlgHom) 1 (nativeLogMeridian (affineTopEquation A g)).val := rfl
  have hR : (nativeLogMeridian (affineTopEquation A g)).val =
      Exterior.Forms.exteriorFormsEquiv R 1
        (Algebraic.Forms.formSymbol R (Fin.cons 1 (fun _ : Fin 1 => affineTopEquation A g))) := by
    rw [nativeLogMeridian_val,Exterior.Forms.exteriorFormsEquiv_symbol]
    simp
    rfl
  rw [hE,hR,← Exterior.Forms.exteriorFormsEquiv_naturality,Algebraic.Forms.pullback_symbol,
    Exterior.Forms.exteriorFormsEquiv_symbol,nativeLogMeridian_val]
  simp [he]

theorem affineTopLogNumeratorEquiv_symm_meridian_symbol (g : A) :
    ((affineTopLogNumeratorEquiv A 1 g).symm (nativeLogMeridian g)).val =
      Exterior.Forms.exteriorFormsEquiv Γ((affineComplexScheme A).left,⊤) 1
        (Algebraic.Forms.formSymbol Γ((affineComplexScheme A).left,⊤)
          (Fin.cons 1 (fun _ : Fin 1 => affineTopEquation A g))) := by
  let e := affineTopLogNumeratorEquiv A 1 g
  have h : e.symm (nativeLogMeridian g) = nativeLogMeridian (affineTopEquation A g) :=
    (congrArg e.symm (affineTopLogNumeratorEquiv_meridian A g).symm).trans (e.symm_apply_apply _)
  rw [h,nativeLogMeridian_val,Exterior.Forms.exteriorFormsEquiv_symbol]
  simp

#print axioms affineTopLogNumeratorEquiv_symm_meridian_symbol

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

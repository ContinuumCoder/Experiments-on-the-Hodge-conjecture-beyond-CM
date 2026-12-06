import MumfordUpstream.CanonicalHolomorphicOpenDirectImage
import MumfordUpstream.HolomorphicDimensionVanishing

/-! The actual holomorphic pole terms of a divisor with finitely marked
critical points, constructed as subpresheaves of complement forms. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {X : TopCat.{0}} {O : Opens X}
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

private abbrev forms (p : ℕ) :=
  (meetWithComplement X O).op ⋙ (Holomorphic.Presheaf.presheafComplex Model X).X p

variable (A : DivisorAtlas X O)

/-- Holomorphic complement forms with the indicated chartwise pole test
and their actual restriction maps. -/
def polePresheaf (p k : ℕ) (S : Set X) : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj W := ModuleCat.of ℂ (poleSubmodule A p k S W.unop)
  map {W W'} f := ModuleCat.ofHom (((forms p).map f).hom.comp (poleSubmodule A p k S W.unop).subtype
    |>.codRestrict (poleSubmodule A p k S W'.unop) (fun w =>
      PoleTest.restrict A (leOfHom f.unop) w.property))
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact congrArg (fun g => g w.val) ((forms p).map_id W)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact congrArg (fun r => r w.val) ((forms p).map_comp f g)

def polePresheafInclusion (p k : ℕ) (S : Set X) : polePresheaf A p k S ⟶ forms (O := O) p where
  app W := ModuleCat.ofHom (poleSubmodule A p k S W.unop).subtype
  naturality _ _ _ := rfl

variable {S : Set X}
  (hCrit : ∀ a x, A.chart a x ∈ S → A.equation a x = 0 ∧ fderiv ℝ (A.equation a) x = 0)

/-- Exterior differentiation on the two actual pole subpresheaves. -/
def polePresheafDifferential : polePresheaf A 4 1 ∅ ⟶ polePresheaf A 5 2 S where
  app W := ModuleCat.ofHom (((Holomorphic.DeRhamComplex.differential Model (↥(W.unop ⊓ O)) 4).comp
      (poleSubmodule A 4 1 ∅ W.unop).subtype).codRestrict (poleSubmodule A 5 2 S W.unop)
    (fun w => PoleTest.differential A hCrit w.property))
  naturality W W' f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact Holomorphic.HolomorphicPullback.pullback_differential _ _ 4 w.val

/-- The canonical two-term presentation required by the point-ideal
filtered comparison. -/
def canonicalPointIdealPoleTerms : PointIdealPoleTerms X O A S where
  four := polePresheaf A 4 1 ∅
  five := polePresheaf A 5 2 S
  d := polePresheafDifferential A hCrit
  inclFour := polePresheafInclusion A 4 1 ∅
  inclFive := polePresheafInclusion A 5 2 S
  differential := by
    ext W w
    change (Holomorphic.DeRhamComplex.complex Model (↥(W.unop ⊓ O))).d 4 5 w.val =
      Holomorphic.DeRhamComplex.differential Model (↥(W.unop ⊓ O)) 4 w.val
    rw [Holomorphic.DeRhamComplex.complex_d]
    rfl
  injectiveFour _ _ _ h := Subtype.ext h
  injectiveFive _ _ _ h := Subtype.ext h
  rangeFour W form := by
    exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun h => ⟨⟨form,h⟩,rfl⟩⟩
  rangeFive W form := by
    exact ⟨fun ⟨u,hu⟩ => hu ▸ u.property,fun h => ⟨⟨form,h⟩,rfl⟩⟩

/-- A complex manifold modelled on five complex coordinates has no
holomorphic forms in degree six. -/
theorem ambientForms_six_isZero : IsZero ((ambientForms X O).X 6) := by
  let G := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
  have h0 : IsZero ((complementPresheafComplex X O).X 6) := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change f = 0
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ Model < 6
    simp [Model]
  have h : IsZero ((ambientFormsNat X O).X 6) := G.map_isZero h0
  exact h.of_iso ((ambientFormsNat X O).extendXIso (ComplexShape.embeddingUpIntGE 0)
    (i := (6 : ℕ)) (i' := (6 : ℤ)) (by decide))

#print axioms canonicalPointIdealPoleTerms
#print axioms ambientForms_six_isZero

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

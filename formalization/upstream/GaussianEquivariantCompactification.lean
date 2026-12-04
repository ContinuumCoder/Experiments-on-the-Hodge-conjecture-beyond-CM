import MumfordUpstream.GaussianWeierstrassMarkedResolution
import MumfordUpstream.GaussianWeierstrassOddOpen

/-! Equivariant compactification of the marked Weierstrass chart, with
the original parameter and a compact graph on the original product. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianWeierstrassProjective MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom
private abbrev V (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

/-- The equivariant compactification and resolution theorem for an involution.
A chosen projective compactification enters through the graph of the map
to it and its transform under the involution. -/
def EquivariantProjectiveResolutionForInvolution : Prop :=
  ∀ {U Y : CS} (i : U ⟶ Y) (s : U ⟶ U),
    IsIntegral U.left → Smooth U.hom → IsIntegral Y.left → Nonempty (Presentation Y) →
    IsOpenImmersion i.left → IsDominant i.left → s ≫ s = 𝟙 _ →
    ∃ (W : Variety) (π : W.toOver ⟶ Y) (v : U ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper π.left ∧ IsOpenImmersion v.left ∧ v ≫ π = i ∧
      IsPullback (𝟙 U.left) v.left i.left π.left ∧ (d ≫ d = 𝟙 _) ∧ v ≫ d = s ≫ v

/-- The covering sign acts over the original parameter on a smooth
projective model of the same marked quotient. -/
theorem exists_gaussianEquivariantQuotient_over_parameter
    (resolve : EquivariantProjectiveResolutionForInvolution) (p : IncidenceIndex → ℂ) :
    ∃ (W : Variety) (π : W.toOver ⟶ gaussianWeierstrassProjective p) (v : V p ⟶ W.toOver)
      (d : W.toOver ⟶ W.toOver),
      IsProper π.left ∧ IsOpenImmersion v.left ∧ v ≫ π = gaussianWeierstrassProjectiveOpen p ∧
      IsPullback (𝟙 (V p).left) v.left (gaussianWeierstrassProjectiveOpen p).left π.left ∧
      (d ≫ d = 𝟙 _) ∧ v ≫ d = gaussianWeierstrassOddOpen p ≫ v ∧
      d ≫ π ≫ gaussianWeierstrassProjectiveParameter p = π ≫ gaussianWeierstrassProjectiveParameter p := by
  let i := gaussianWeierstrassProjectiveOpen p
  let s := gaussianWeierstrassOddOpen p
  let c := gaussianWeierstrassProjectiveParameter p
  let : IsIntegral (V p).left := inferInstanceAs (IsIntegral (Spec (.of (WeierstrassOpenRing p))))
  obtain ⟨W,π,v,d,hπ,hv,h,hPull,hSquare,hSign⟩ := resolve i s inferInstance
    (gaussianWeierstrassOpen_smooth p) (gaussianWeierstrassProjective_isIntegral p)
    (gaussianWeierstrassProjective_projective p) (gaussianWeierstrassProjectiveOpen_isOpenImmersion p)
    (gaussianWeierstrassProjectiveOpen_isDominant p) (gaussianWeierstrassOddOpen_sq p)
  letI : IsOpenImmersion v.left := hv
  letI : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  letI : IsDominant v.left := ⟨(dense_iff_closure_eq.mpr (genericPoint_spec W.toOver.left)).mono
    (singleton_subset_iff.mpr ⟨genericPoint (V p).left, genericPoint_eq_of_isOpenImmersion v.left⟩)⟩
  refine ⟨W,π,v,d,hπ,hv,h,hPull,hSquare,hSign,?_⟩
  have hRestrict : v ≫ d ≫ π ≫ c = v ≫ π ≫ c := by
    rw [← Category.assoc v d, hSign, Category.assoc, ← Category.assoc v π, h,
      gaussianWeierstrassProjectiveOpen_parameter, gaussianWeierstrassOddOpen_over_parameter]
  letI : IsSeparated (ProjectiveLine.structureMap ℂ) := inferInstance
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (ProjectiveLine.structureMap ℂ)
    ((d ≫ π ≫ c).w.trans (π ≫ c).w.symm) v.left
  exact congrArg Over.Hom.left hRestrict

#print axioms exists_gaussianEquivariantQuotient_over_parameter

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

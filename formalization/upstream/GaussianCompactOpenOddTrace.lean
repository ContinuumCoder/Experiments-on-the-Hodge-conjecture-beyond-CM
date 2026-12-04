import MumfordUpstream.GaussianCompactInvariantTrace
import MumfordUpstream.GaussianWeierstrassOddOpen

/-! The degree-normalized trace on the compact graph admits a source
class pulled back from the compact quotient whose restriction to the
actual ordered open is odd. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev S (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev T (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n
private abbrev points {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev P := gaussianCompactBettiProduct p hp
private abbrev j := gaussianCompactBettiOpen p hp

def gaussianOrderedSign : gaussianOrderedTop p ⟶ gaussianOrderedTop p :=
  TopCat.ofHom ⟨gaussianOrderedOdd p, (gaussianOrderedOdd p).continuous⟩

/-- Compact quotient pullbacks with odd restriction to the marked ordered chart. -/
def compactGaussianOpenOdd {D W : Variety}
    (f : D.toOver ⟶ W.toOver) (u : S p ⟶ D.toOver) : Submodule ℚ (D.rationalCohomology 5) :=
  (pullback f 5).range ⊓
    (((pull (gaussianOrderedSign p) 5).hom.comp (pull (points u) 5).hom) +
      (pull (points u) 5).hom).ker

/-- Both the prescribed signed restriction and the exact normalized
projected compact trace come from a single class. -/
theorem gaussianOpenOdd_projectedTrace_of_invariant {D W : Variety}
    (b : D.toOver ⟶ (P p hp).toOver) (f : D.toOver ⟶ W.toOver)
    (u : S p ⟶ D.toOver) (v : T p ⟶ W.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (hB : IsPullback (𝟙 (S p).left) u.left (j p hp).left b.left)
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (hpF : IsProper f.left)
    (hη : f.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hdeg : f.left.residueDegree (genericPoint D.carrier) = 1536)
    (hD : 5 + 5 = 2 * D.complexDimension) (hW : 5 + 5 = 2 * W.complexDimension)
    (hP : 5 + 5 = 2 * (P p hp).complexDimension)
    (hb : ∀ α, pushforward b 5 5 5 hD hP (pullback b 5 α) = α)
    (hf : ∀ β, pushforward f 5 5 5 hD hW (pullback f 5 β) = (1536 : ℚ) • β)
    (proj adjoint : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing (P p hp) 5 5 hP (proj a) c = pairing (P p hp) 5 5 hP a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (α : (P p hp).rationalCohomology 5)
    (ha : ∀ g : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p g)) 5 (pull (points (j p hp)) 5 α) =
      pull (points (j p hp)) 5 α)
    (hOdd : pull (gaussianOrderedSign p) 5 (pull (points (j p hp)) 5 α) =
      -pull (points (j p hp)) 5 α) :
    ∃ w ∈ compactGaussianOpenOdd p f u,
      proj (pushforward b 5 5 5 hD hP w) = proj α := by
  have hC : u ≫ b = j p hp := by
    apply Over.OverMorphism.ext
    exact hB.w.symm.trans (Category.id_comp _)
  have he : pull (points u) 5 (pullback b 5 α) = pull (points (j p hp)) 5 α := by
    change pull (points u) 5 (pull (points b) 5 α) = _
    rw [pull_comp, ← schemeComplexPointsFunctor.map_comp, hC]
  let β := (1536 : ℚ)⁻¹ • pushforward f 5 5 5 hD hW (pullback b 5 α)
  let w := pullback f 5 β
  refine ⟨w, ⟨⟨β,rfl⟩,?_⟩, ?_⟩
  · have hn := compactGaussianLift_of_invariant p hp f u v hF hpF hη hdeg 5 5 hD hW
      (pullback b 5 α) (by simpa only [he] using ha)
    change pull (points u) 5 w = _ at hn
    rw [he] at hn
    change pull (gaussianOrderedSign p) 5 (pull (points u) 5 w) +
      pull (points u) 5 w = 0
    rw [hn, hOdd, neg_add_cancel]
  · have hTrace := projectedGaussianTrace_of_invariant p hp b f u v hB hF hpF hη hdeg
      hD hW hP hb hf proj adjoint hAdj hIm α ha
    change proj (pushforward b 5 5 5 hD hP (pullback f 5 ((1536 : ℚ)⁻¹ • _))) = _
    rw [map_smul, map_smul, map_smul, hTrace, smul_smul, inv_mul_cancel₀, one_smul]
    norm_num

#print axioms gaussianOpenOdd_projectedTrace_of_invariant

end
end MumfordUpstream.GaussianWeierstrassGraphComparison

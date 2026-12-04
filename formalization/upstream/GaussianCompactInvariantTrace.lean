import MumfordUpstream.GaussianMarkedGraphSupport
import MumfordUpstream.GaussianSingularDescent
import MumfordUpstream.ProperOpenPushPull

/-! Extending an invariant class from the marked Gaussian chart by the
normalized proper pushforward and removing its compact boundary. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.BettiPushforwardOpen MumfordUpstream.ProperOpenPushPull
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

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

private theorem pull_id (X : TopCat.{0}) (n : ℕ) (a : H X n) : pull (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q X n) a

private theorem pull_iso_injective {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ) :
    Function.Injective (pull e.hom n) := by
  intro a b h
  have he := congrArg (pull e.inv n) h
  rw [pull_comp e.inv e.hom n a, pull_comp e.inv e.hom n b, e.inv_hom_id] at he
  exact (pull_id Y n a).symm.trans (he.trans (pull_id Y n b))

private def chartIso {X Y : CS} (j : X ⟶ Y) [IsOpenImmersion j.left]
    (U : Opens (schemeComplexPointsFunctor.obj Y)) (hU : range (points j) = (U : Set _)) :
    schemeComplexPointsFunctor.obj X ≅ TopCat.of U :=
  TopCat.isoOfHomeo ((schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hU))

private theorem chartIso_comp {X Y : CS} (j : X ⟶ Y) [IsOpenImmersion j.left]
    (U : Opens (schemeComplexPointsFunctor.obj Y)) (hU : range (points j) = (U : Set _)) :
    (chartIso j U hU).hom ≫ U.inclusion' = points j := rfl

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

include hp in
/-- On the actual compact comparison, an invariant restricted class
pulls back from the normalized projective pushforward up to the marked
boundary. -/
theorem compactGaussianLift_of_invariant {D W : Variety}
    (f : D.toOver ⟶ W.toOver) (u : S p ⟶ D.toOver) (v : T p ⟶ W.toOver)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left]
    (hF : IsPullback (gaussianWeierstrassOpenMap p).left u.left v.left f.left)
    (hpF : IsProper f.left)
    (hη : f.left (genericPoint D.carrier) = genericPoint W.carrier)
    (hdeg : f.left.residueDegree (genericPoint D.carrier) = 1536)
    (n m : ℕ) (hnD : n+m=2*D.complexDimension) (hnW : n+m=2*W.complexDimension)
    (a : D.rationalCohomology n)
    (ha : ∀ g : OrderedRotations, pull (TopCat.ofHom (gaussianRotation p g)) n
      (pull (points u) n a) = pull (points u) n a) :
    pull (points u) n (pullback f n
      ((1536 : ℚ)⁻¹ • pushforward f n n m hnD hnW a)) = pull (points u) n a := by
  obtain ⟨b, hb⟩ := exists_gaussianSingularPullback_of_invariant p hp n (pull (points u) n a) ha
  let V : Opens (schemeComplexPointsFunctor.obj W.toOver) :=
    ⟨range (points v), (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion v).isOpen_range⟩
  let U := (Opens.map (pointsMap f)).obj V
  let g := inverseImageOpenMap (pointsMap f) V
  have hU : range (points u) = U.1 := complexPoint_range_eq_preimage_of_pullback _ _ _ _ hF
  let e := chartIso u U hU
  let e' := chartIso v V rfl
  let b₀ := pull e'.inv n b
  have hb₀ : pull e'.hom n b₀ = b := by
    change pull e'.hom n (pull e'.inv n b) = b
    rw [pull_comp e'.hom e'.inv, e'.hom_inv_id, pull_id]
  have hc : points u ≫ pointsMap f = points (gaussianWeierstrassOpenMap p) ≫ points v := by
    rw [← schemeComplexPointsFunctor.map_comp, ← schemeComplexPointsFunctor.map_comp]
    exact congrArg (fun k => schemeComplexPointsFunctor.map k) (Over.OverMorphism.ext hF.w.symm)
  have hd : e.hom ≫ g = gaussianWeierstrassTopMap p ≫ e'.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hc x
  have hcomp : pull U.inclusion' n a = pull g n b₀ := by
    apply pull_iso_injective e n
    calc
      _ = pull (e.hom ≫ U.inclusion') n a := pull_comp e.hom U.inclusion' n a
      _ = pull (points u) n a := congrArg (fun k => pull k n a) (chartIso_comp u U hU)
      _ = pull (gaussianWeierstrassTopMap p) n b := hb.symm
      _ = pull (gaussianWeierstrassTopMap p) n (pull e'.hom n b₀) :=
        congrArg (pull (gaussianWeierstrassTopMap p) n) hb₀.symm
      _ = pull (gaussianWeierstrassTopMap p ≫ e'.hom) n b₀ := pull_comp _ _ n b₀
      _ = pull (e.hom ≫ g) n b₀ := congrArg (fun k => pull k n b₀) hd.symm
      _ = _ := (pull_comp e.hom g n b₀).symm
  have hd₀ : f.left.residueDegree (genericPoint D.carrier) ≠ 0 := by rw [hdeg]; decide
  have hG := restrict_normalized_pushforward_of_openLift f V
    (pointsMap f).hom.continuous.isProperMap
    (inverseImageOpenMap_isProperMap_of_compact (pointsMap f) V)
    hpF hη n m hnD hnW hd₀ a b₀ hcomp
  rw [hdeg] at hG
  let A := (1536 : ℚ)⁻¹ • pushforward f n n m hnD hnW a
  change pull (points u) n (pull (pointsMap f) n A) = _
  calc
    _ = pull (points u ≫ pointsMap f) n A := pull_comp _ _ n A
    _ = pull (gaussianWeierstrassTopMap p ≫ points v) n A := congrArg (fun k => pull k n A) hc
    _ = pull (gaussianWeierstrassTopMap p) n (pull (points v) n A) := (pull_comp _ _ n A).symm
    _ = pull (gaussianWeierstrassTopMap p) n (pull (e'.hom ≫ V.inclusion') n A) :=
      congrArg (fun k => pull (gaussianWeierstrassTopMap p) n (pull k n A)) (chartIso_comp v V rfl).symm
    _ = pull (gaussianWeierstrassTopMap p) n (pull e'.hom n (pull V.inclusion' n A)) :=
      congrArg (pull (gaussianWeierstrassTopMap p) n) (pull_comp _ _ n A).symm
    _ = pull (gaussianWeierstrassTopMap p) n (pull e'.hom n b₀) :=
      congrArg (fun w => pull (gaussianWeierstrassTopMap p) n (pull e'.hom n w)) hG
    _ = pull (gaussianWeierstrassTopMap p) n b := congrArg (pull (gaussianWeierstrassTopMap p) n) hb₀
    _ = _ := hb

private abbrev P := gaussianCompactBettiProduct p hp
private abbrev j := gaussianCompactBettiOpen p hp

/-- The normalized graph identity now requires invariance of the
restricted source class. The compact target lift is the pushforward
constructed above. -/
theorem projectedGaussianTrace_of_invariant {D W : Variety}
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
      pull (points (j p hp)) 5 α) :
    proj (pushforward b 5 5 5 hD hP
      (pullback f 5 (pushforward f 5 5 5 hD hW (pullback b 5 α)))) = (1536 : ℚ) • proj α := by
  let β := (1536 : ℚ)⁻¹ • pushforward f 5 5 5 hD hW (pullback b 5 α)
  have hC : u ≫ b = j p hp := by
    apply Over.OverMorphism.ext
    exact hB.w.symm.trans (Category.id_comp _)
  have he : pull (points u) 5 (pullback b 5 α) = pull (points (j p hp)) 5 α := by
    change pull (points u) 5 (pull (points b) 5 α) = _
    rw [pull_comp, ← schemeComplexPointsFunctor.map_comp, hC]
  have hLift := compactGaussianLift_of_invariant p hp f u v hF hpF hη hdeg 5 5 hD hW
    (pullback b 5 α) (by simpa only [he] using ha)
  apply projectedGaussianTrace_of_openLift p hp b f u v hB hF hD hW hP hb hf proj adjoint hAdj hIm α β
  let O : Opens (schemeComplexPointsFunctor.obj D.toOver) :=
    ⟨range (points u), (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u).isOpen_range⟩
  let e := chartIso u O rfl
  change pull O.inclusion' 5 (pullback b 5 α - pullback f 5 β) = 0
  apply pull_iso_injective e 5
  let w := pullback b 5 α - pullback f 5 β
  calc
    _ = pull (e.hom ≫ O.inclusion') 5 w := pull_comp _ _ _ w
    _ = pull (points u) 5 w := congrArg (fun k => pull k 5 w) (chartIso_comp u O rfl)
    _ = 0 := by
      change (pull (points u) 5).hom (pullback b 5 α - pullback f 5 β) = 0
      rw [map_sub, sub_eq_zero]
      exact hLift.symm
    _ = _ := ((pull e.hom 5).hom.map_zero).symm

#print axioms compactGaussianLift_of_invariant
#print axioms projectedGaussianTrace_of_invariant

end

end MumfordUpstream.GaussianWeierstrassGraphComparison

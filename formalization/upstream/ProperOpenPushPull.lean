import MumfordUpstream.BettiPushforwardOpen
import MumfordUpstream.BirationalPushPull
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace

/-! Projection with compact supports and push–pull on the genuine
inverse image of an open under a proper map. -/

namespace MumfordUpstream.ProperOpenPushPull

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.BettiPushforwardOpen
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.CompactSupportOpenProper
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open CompactSupportCohomology CompactSupportColimit CompactSupportExcision
open ProperCompactSupportPullback CompactSupportDualCohomology ComplexManifoldTrace
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCupCohomology.Cycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace.Constructions

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev Hc (X : TopCat.{0}) (n : ℕ) := compactSupportedCohomology Q X n
private abbrev top (X : Variety) := TopCat.of X.analyticSpace

/-- Pullback by a proper map preserves the product of a compactly
supported class with an ordinary class. -/
theorem properPullback_rightCup {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (f : X ⟶ Y) (hf : IsProperMap f) (r s : ℕ) (a : Hc Y r) (b : H Y s) :
    compactSupportedCohomologyProperPullback Q f hf (r + s) (compactCohomologyRightCup Y r s b a) =
      compactCohomologyRightCup X r s (Functor.singularCohomologyPullback Q f s b)
        (compactSupportedCohomologyProperPullback Q f hf r a) := by
  obtain ⟨K, a, rfl⟩ := compactSupportedCohomology_exists_stage Q Y r a
  rw [compactCohomologyRightCup_stage]
  have h₁ := ConcreteCategory.congr_hom (compactSupportCohomologyι_properPullback Q f hf K (r+s))
    (relativeAbsoluteCohomologyCup (R := ℚ) Y (K : Set Y)ᶜ r s a b)
  have h₂ := ConcreteCategory.congr_hom (compactSupportCohomologyι_properPullback Q f hf K r) a
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [h₁, h₂, compactCohomologyRightCup_stage]
  apply congrArg (compactSupportCohomologyι Q X (properCompactPreimage f hf K) (r+s)).hom
  exact relativeAbsoluteCohomologyCup_pullback X _ f
    (fun _ hx => hx) r s a b

private theorem extension_degreeCast {M : TopCat.{0}} [T2Space M]
    (O : Opens M) {m n : ℕ} (h : m = n) (a : Hc (TopCat.of O) m) :
    (eqToHom (congrArg (Hc M) h)) (compactSupportOpenExtension O m a) =
      compactSupportOpenExtension O n ((eqToHom (congrArg (Hc (TopCat.of O)) h)) a) := by
  subst n
  simp

private theorem rationalH0Augmentation_eq_evaluate_unit (M : TopCat.{0})
    (a : (Evaluation.singularScalarChains (R := ℚ) M).homology 0) :
    CapAugmentation.rationalH0Augmentation M a =
      Evaluation.singularEvaluation Q M 0
        (OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.singularCohomologyCupUnit M) a := by
  let Z := Evaluation.singularScalarChains (R := ℚ) M
  obtain ⟨z, rfl⟩ := ChainRepresentatives.chainClass_surjective Z 0 a
  let u : Representatives.singularCocycles Q M 0 :=
    OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cocycleCupUnit (R := ℚ) (TopCat.toSSet.obj M)
  let c := OAI.AlgebraicTopology.Products.Cup.singularCupUnit (R := ℚ) M
  change CapAugmentation.rationalZeroChainAugmentation M z.val =
    Evaluation.singularEvaluation Q M 0 (Representatives.singularClass Q M 0 u)
      (ChainRepresentatives.chainClass Z 0 z)
  rw [Evaluation.singularEvaluation_class_class]
  have h : CapAugmentation.rationalZeroChainAugmentation M =
      ChainDual.singularDegreewiseChainDualEquiv Q M 0 c := by
    apply ChainDual.chainFunctional_ext (TopCat.toSSet.obj M) Q
    intro s
    rw [CapAugmentation.rationalZeroChainAugmentation_simplex]
    symm
    exact (ChainDual.degreewiseChainDualEquiv_simplex (TopCat.toSSet.obj M) Q c s).trans
      (OAI.AlgebraicTopology.Products.Cup.evaluation_cupUnit (R := ℚ) (TopCat.toSSet.obj M) s)
  exact LinearMap.congr_fun h z.val

private theorem compactManifoldTrace_eq_evaluation (X : Variety) (n : ℕ) (hn : n = 2 * X.complexDimension)
    (c : Hc (top X) n) :
    complexManifoldTrace X.complexDimension (M := X.analyticSpace)
      (eqToHom (congrArg (Hc (top X)) hn) c) =
    Evaluation.singularEvaluation Q (top X) n (compactSupportedCohomologyForget Q (top X) n c)
      (rationalFundamental X n hn) := by
  subst n
  let k := 2 * X.complexDimension
  let a := compactSupportedCohomologyForget Q (top X) k c
  have h := ConcreteCategory.congr_hom
    (CompactMeaning.compactSupportCap_eq_ordinaryCap X.complexDimension (M := X.analyticSpace) k 0 rfl) c
  change (X.poincareDuality k 0 rfl).hom a =
    ComplexManifoldCap.complexManifoldCompactSupportCap X.complexDimension (M := X.analyticSpace) k 0 rfl c at h
  change CapAugmentation.rationalH0Augmentation (top X)
    (ComplexManifoldCap.complexManifoldCompactSupportCap X.complexDimension (M := X.analyticSpace) k 0 rfl c) = _
  rw [← h, rationalH0Augmentation_eq_evaluate_unit]
  change pairing X k 0 rfl a (UnitCap.cohomologyUnit X) = _
  rw [pairing_eq_evaluate_cup]
  rw [show UnitCap.cohomologyUnit X = OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.singularCohomologyCupUnit
      (R := ℚ) (top X) from rfl]
  rw [OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCup_cupUnit]
  rfl

variable {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (V : Opens (top Y))
  (hf : IsProperMap (pointsMap f))
  (hg : IsProperMap (inverseImageOpenMap (pointsMap f) V))

private abbrev U := (Opens.map (pointsMap f)).obj V
private abbrev g := inverseImageOpenMap (pointsMap f) V

/-- A compact orientation-degree identity implies push–pull in every
degree on the open, with no covering-space hypothesis along the branch locus. -/
theorem openPushPull_of_compactTrace (s r : ℕ)
    (hX : s + r = 2 * X.complexDimension) (hY : s + r = 2 * Y.complexDimension)
    (d : ℚ)
    (hTrace : ∀ c : Hc (top Y) (r + s),
      complexManifoldTrace X.complexDimension (M := X.analyticSpace)
        (eqToHom (congrArg (Hc (top X)) (by omega : r+s=2*X.complexDimension))
          (compactSupportedCohomologyProperPullback Q (pointsMap f) hf (r + s) c)) =
      d • complexManifoldTrace Y.complexDimension (M := Y.analyticSpace)
        (eqToHom (congrArg (Hc (top Y)) (by omega : r+s=2*Y.complexDimension)) c))
    (a : H (TopCat.of V) s) :
    openPushforward f V hg s s r hX hY
      (Functor.singularCohomologyPullback Q (g f V) s a) = d • a := by
  let O := U f V
  let bX : r+s = 2*X.complexDimension := by omega
  let bY : r+s = 2*Y.complexDimension := by omega
  let TRX := complexManifoldTrace X.complexDimension (M := O)
  let TRY := complexManifoldTrace Y.complexDimension (M := V)
  let tX := eqToHom (congrArg (Hc (TopCat.of O)) bX)
  let tY := eqToHom (congrArg (Hc (TopCat.of V)) bY)
  have scale (c : Hc (TopCat.of V) (r+s)) :
      TRX (tX (compactSupportedCohomologyProperPullback Q (g f V) hg (r+s) c)) =
        d • TRY (tY c) := by
    rw [← complexManifoldTrace_open_apply X.complexDimension O,
      ← complexManifoldTrace_open_apply Y.complexDimension V]
    rw [← extension_degreeCast O bX, ← extension_degreeCast V bY]
    have hn := ConcreteCategory.congr_hom
      (compactSupportOpenExtension_properPullback (pointsMap f) V hf hg (r+s)) c
    change compactSupportedCohomologyProperPullback Q (pointsMap f) hf (r+s)
      (compactSupportOpenExtension V (r+s) c) =
      compactSupportOpenExtension O (r+s)
        (compactSupportedCohomologyProperPullback Q (g f V) hg (r+s) c) at hn
    rw [← hn]
    exact hTrace _
  let PD := Manifold.complexManifold_hasCanonicalPoincareDuality Y.complexDimension (M := V)
  apply (Property.HasCanonicalPoincareDuality.cohomology_eq_iff_compactSupportEvaluation_eq
    Y.complexDimension PD s r hY _ _).mpr
  intro b
  change Evaluation.singularEvaluation Q (TopCat.of V) s
    (openPushforward f V hg s s r hX hY (Functor.singularCohomologyPullback Q (g f V) s a))
    ((Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) r s bY).hom b) =
    Evaluation.singularEvaluation Q (TopCat.of V) s (d • a)
    ((Manifold.complexManifoldPoincareDuality Y.complexDimension (M := V) r s bY).hom b)
  rw [openPushforward_eval, map_smul, LinearMap.smul_apply]
  change compactSupportEvaluation X.complexDimension (M := O) s r hX
    (Functor.singularCohomologyPullback Q (g f V) s a)
    (compactSupportedCohomologyProperPullback Q (g f V) hg r b) =
    d • compactSupportEvaluation Y.complexDimension (M := V) s r hY a b
  rw [← compactCohomologyRightCup_trace X.complexDimension r s bX,
    ← compactCohomologyRightCup_trace Y.complexDimension r s bY,
    ← properPullback_rightCup (g f V) hg]
  exact scale (compactCohomologyRightCup (TopCat.of V) r s a b)

include hf in
/-- A proper morphism of projective varieties realizes its generic
residue degree on the push–pull for every open of its target. -/
theorem openPushPull_of_genericPoint
    (hproper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (s r : ℕ) (hX : s+r=2*X.complexDimension) (hY : s+r=2*Y.complexDimension)
    (a : H (TopCat.of V) s) :
    openPushforward f V hg s s r hX hY
      (Functor.singularCohomologyPullback Q (g f V) s a) =
    (f.left.residueDegree (genericPoint X.carrier) : ℚ) • a := by
  apply openPushPull_of_compactTrace f V hf hg s r hX hY
  intro c
  have bX : r+s=2*X.complexDimension := by omega
  have bY : r+s=2*Y.complexDimension := by omega
  rw [compactManifoldTrace_eq_evaluation X (r+s) bX, compactManifoldTrace_eq_evaluation Y (r+s) bY]
  have he := ConcreteCategory.congr_hom
    (compactSupportedCohomologyProperPullback_forget Q (pointsMap f) hf (r+s)) c
  change compactSupportedCohomologyForget Q (top X) (r+s)
      (compactSupportedCohomologyProperPullback Q (pointsMap f) hf (r+s) c) =
    Functor.singularCohomologyPullback Q (pointsMap f) (r+s)
      (compactSupportedCohomologyForget Q (top Y) (r+s) c) at he
  rw [he, EvaluationNaturality.singularEvaluation_naturality,
    fundamental_pushforward_of_genericPoint f hproper hη (r+s) bX bY, map_smul]

include hf hg in
/-- If the restriction of a compact class descends on an open, the
normalized compact pushforward extends its descended class. -/
theorem restrict_normalized_pushforward_of_openLift
    (hproper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (s r : ℕ) (hX : s+r=2*X.complexDimension) (hY : s+r=2*Y.complexDimension)
    (hdegree : f.left.residueDegree (genericPoint X.carrier) ≠ 0)
    (a : X.rationalCohomology s) (b : H (TopCat.of V) s)
    (h : Functor.singularCohomologyPullback Q (U f V).inclusion' s a =
      Functor.singularCohomologyPullback Q (g f V) s b) :
    Functor.singularCohomologyPullback Q V.inclusion' s
      ((f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹ • pushforward f s s r hX hY a) = b := by
  change (Functor.singularCohomologyPullback Q V.inclusion' s).hom
    ((f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹ • pushforward f s s r hX hY a) = b
  rw [map_smul]
  change (f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹ •
    Functor.singularCohomologyPullback Q V.inclusion' s (pushforward f s s r hX hY a) = b
  rw [restrict_pushforward_eq_openPushforward f V hf hg s s r hX hY a, h,
    openPushPull_of_genericPoint f V hf hg hproper hη s r hX hY b,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdegree), one_smul]

#print axioms properPullback_rightCup
#print axioms openPushPull_of_compactTrace
#print axioms openPushPull_of_genericPoint
#print axioms restrict_normalized_pushforward_of_openLift

end

end MumfordUpstream.ProperOpenPushPull

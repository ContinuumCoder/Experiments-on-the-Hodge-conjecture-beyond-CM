import MumfordUpstream.CyclicPeriodAlgebraicOneFormEmbedding
import MumfordUpstream.AlgebraicFirstFiltrationLinear

/-! Finite order of the native deck action on closed representatives of
the algebraic first filtration. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
open scoped KaehlerDifferential

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial b p))]
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

local notation "X" => compactPeriodOver b p hp
local notation "T" => firstTruncationClosedRepresentatives X
local notation "E" => CurveField b p

private theorem compactPeriodDeckField_pow_covering (n : ℕ) :
    ((compactPeriodDeckField b p ζ hζ)^n) (coveringCoordinate b p) =
      algebraMap ℂ E (ζ ^ n) * coveringCoordinate b p := by
  let g := compactPeriodDeckField b p ζ hζ
  have hbase (z : ℂ) : g (algebraMap ℂ E z) = algebraMap ℂ E z := by
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) E]
    exact g.commutes _
  change (g ^ n) (coveringCoordinate b p) = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hbase, compactPeriodDeckField_coveringCoordinate,
      pow_succ', map_mul]
    ring

theorem compactPeriodDeckField_order : (compactPeriodDeckField b p ζ hζ) ^ b.coverDegree = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  change ((compactPeriodDeckField b p ζ hζ) ^ b.coverDegree) (coveringCoordinate b p) = _
  rw [compactPeriodDeckField_pow_covering, hζ, map_one, one_mul]
  rfl

/-- Deck pullback on the actual subspace of closed representatives. -/
def periodClosedDeck : Module.End ℂ T :=
  firstTruncationClosedPullback (compactPeriodDeckOver b p hp ζ hζ).hom

/-- Taking the global representative precedes the original algebraic
one-form deck action. -/
theorem periodClosedDeck_globalSection (s : T) :
    firstTruncationGlobalSectionEquiv X (periodClosedDeck b p hp ζ hζ s).val =
      MumfordUpstream.AlgebraicOneFormPullback.pullback (compactPeriodDeckOver b p hp ζ hζ).hom ⊤
        (firstTruncationGlobalSectionEquiv X s.val) :=
  firstTruncationRepresentativePullback_globalSection (compactPeriodDeckOver b p hp ζ hζ).hom s.val

/-- The actual deck pullback on closed representatives has the expected
finite exponent. Detection uses the injective function-field comparison. -/
theorem periodClosedDeck_order : periodClosedDeck b p hp ζ hζ ^ b.coverDegree = 1 := by
  let D := periodClosedDeck b p hp ζ hζ
  let g := compactPeriodDeckField b p ζ hζ
  let e := firstTruncationGlobalSectionEquiv X
  let m := algebraicPeriodOneForms_meromorphic b p hp
  let a (s : T) := curveDifferentialCoordinate b p (m (e s.val))
  have ha : Function.Injective a := (curveDifferentialCoordinate b p).injective.comp
    ((algebraicPeriodOneForms_meromorphic_injective b p hp).comp
      (e.injective.comp Subtype.val_injective))
  have hs (s : T) : a (D s) = g (a s) := by
    change curveDifferentialCoordinate b p (m (e (D s).val)) = _
    rw [show e (D s).val = _ from periodClosedDeck_globalSection b p hp ζ hζ s,
      algebraicPeriodOneForms_meromorphic_deck]
    exact (curveDifferentialCoordinate b p).apply_symm_apply _
  have hpow (n : ℕ) (s : T) : a ((D^n) s) = (g^n) (a s) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, hs, ih, pow_succ', AlgEquiv.mul_apply]
  apply LinearMap.ext
  intro s
  apply ha
  change a ((D ^ b.coverDegree) s) = a s
  rw [hpow, compactPeriodDeckField_order]
  rfl

#print axioms compactPeriodDeckField_order
#print axioms periodClosedDeck_order

end

end MumfordUpstream.CyclicPeriodCompactCurve

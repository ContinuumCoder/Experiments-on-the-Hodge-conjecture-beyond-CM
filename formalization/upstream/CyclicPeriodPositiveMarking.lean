import MumfordUpstream.CyclicPeriodConnected
import MumfordUpstream.CyclicPeriodBettiCharacterBound
import MumfordUpstream.CyclicPeriodCupNaturality
import MumfordUpstream.CurveTopTraceTransport
import MumfordUpstream.PeriodPairingTransport

/-! A deck-equivariant compact marking preserves the sign of the
actual period pairing. The inverse primitive character has unequal
positive and negative dimensions. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.CurveTopTraceTransport MumfordUpstream.PeriodPairingTransport

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (b : CoverType) {p q : IncidenceIndex → ℂ}
  (hp : Function.Injective p) (hq : Function.Injective q)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev P (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p h)
private abbrev D (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) :=
  schemeComplexPointsFunctor.map (compactPeriodDeckOver b p h ζ hζ).hom
private abbrev E (b : CoverType) (p : IncidenceIndex → ℂ) (h : Function.Injective p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) :=
  compactPeriodDeckEigenspace b p h ζ hζ ζ⁻¹

theorem compactPeriod_pullback_mem_inverseEigenspace (f : P b p hp ⟶ P b q hq)
    (hF : D b p hp ζ hζ ≫ f = f ≫ D b q hq ζ hζ)
    (x : E b q hq ζ hζ) :
    Functor.singularCohomologyPullback C f 1 x.val ∈ E b p hp ζ hζ := by
  have hx : Functor.singularCohomologyPullback C (D b q hq ζ hζ) 1 x.val = ζ⁻¹ • x.val :=
    sub_eq_zero.mp x.property
  apply sub_eq_zero.mpr
  change Functor.singularCohomologyPullback C (D b p hp ζ hζ) 1
    (Functor.singularCohomologyPullback C f 1 x.val) =
      ζ⁻¹ • (Functor.singularCohomologyPullback C f 1 x.val)
  rw [← ConcreteCategory.comp_apply, ← Functor.singularCohomologyPullback_comp, hF,
    Functor.singularCohomologyPullback_comp, ConcreteCategory.comp_apply, hx, map_smul]

/-- The homeomorphism gives an actual equivalence on the compact
primitive Betti spaces by ordinary pullback. -/
def compactPeriodInverseEigenMarkingEquiv (g : P b p hp ≃ₜ P b q hq)
    (hg : ∀ x, g (D b p hp ζ hζ x) = D b q hq ζ hζ (g x)) :
    E b q hq ζ hζ ≃ₗ[ℂ] E b p hp ζ hζ := by
  let G := TopCat.isoOfHomeo g
  have hForward : D b p hp ζ hζ ≫ G.hom = G.hom ≫ D b q hq ζ hζ := TopCat.ext hg
  have hBack : D b q hq ζ hζ ≫ G.inv = G.inv ≫ D b p hp ζ hζ := by
    apply TopCat.ext
    intro y
    apply g.injective
    change g (g.symm (D b q hq ζ hζ y)) = g (D b p hp ζ hζ (g.symm y))
    rw [hg, g.apply_symm_apply, g.apply_symm_apply]
  let B := (Functor.singularCohomologyFunctor C 1).mapIso G.op
  exact
    { toFun := fun x => ⟨B.hom x.val, compactPeriod_pullback_mem_inverseEigenspace b hp hq ζ hζ _ hForward x⟩
      invFun := fun x => ⟨B.inv x.val, compactPeriod_pullback_mem_inverseEigenspace b hq hp ζ hζ _ hBack x⟩
      left_inv := fun x => Subtype.ext (B.toLinearEquiv.left_inv x.val)
      right_inv := fun x => Subtype.ext (B.toLinearEquiv.right_inv x.val)
      map_add' := fun x y => Subtype.ext (map_add B.hom.hom x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul B.hom.hom a x.val) }

private theorem trace_nonzero_of_holomorphic_dim_one (p : IncidenceIndex → ℂ) (h : Function.Injective p)
    (hdim : Module.finrank ℂ
      ((compactPeriodVariety b p h).pureBettiSubspace 1 0 ⊓ E b p h ζ hζ :
        Submodule ℂ (compactPeriodBettiH1 b p h)) = 1) :
    fubiniStudyTopTrace (compactPeriodVariety b p h) 0 ≠ 0 := by
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp hdim
  have hPos := compactPeriodCupForm_positive b p h x.val x.property.1
    (fun he => hx (Subtype.ext he))
  intro hz
  unfold compactPeriodCupForm at hPos
  rw [show fubiniStudyTopTrace (compactPeriodVariety b p h) 0 = 0 from hz] at hPos
  simp at hPos

/-- Comparing compact Betti classes along a deck-equivariant marking
scales the original pairing by a positive real scalar. Only one of the
two ranks is needed, as the marking transports the primitive space. -/
theorem compactPeriodCupForm_positive_scale_of_marking
    (hζprim : IsPrimitiveRoot ζ b.coverDegree) (hRef : Module.finrank ℂ (E b p hp ζ hζ) = 6)
    (g : P b p hp ≃ₜ P b q hq)
    (hg : ∀ x, g (D b p hp ζ hζ x) = D b q hq ζ hζ (g x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : compactPeriodBettiH1 b q hq,
      compactPeriodCupForm b p hp
        (Functor.singularCohomologyPullback C (TopCat.isoOfHomeo g).hom 1 x)
        (Functor.singularCohomologyPullback C (TopCat.isoOfHomeo g).hom 1 y) =
          (r : ℂ) * compactPeriodCupForm b q hq x y := by
  let V := compactPeriodVariety b p hp
  let W := compactPeriodVariety b q hq
  let : PathConnectedSpace V.analyticSpace := compactPeriodPoints_pathConnectedSpace b p hp
  let : PathConnectedSpace W.analyticSpace := compactPeriodPoints_pathConnectedSpace b q hq
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : Fact (Irreducible (coverPolynomial b q)) := ⟨coverPolynomial_irreducible b q hq⟩
  let R := E b p hp ζ hζ
  let S := E b q hq ζ hζ
  let e := compactPeriodInverseEigenMarkingEquiv b hp hq ζ hζ g hg
  have hMoved : Module.finrank ℂ S = 6 := e.finrank_eq.trans hRef
  obtain ⟨hVpos,hVneg⟩ := compactPeriodBetti_inverse_hodge_finranks b p hp ζ hζ hζprim hRef
  obtain ⟨hWpos,hWneg⟩ := compactPeriodBetti_inverse_hodge_finranks b q hq ζ hζ hζprim hMoved
  obtain ⟨r,hr,hTr⟩ := compare_curveTopTraces V W (compactPeriod_complexDimension b p hp)
    (compactPeriod_complexDimension b q hq)
    (trace_nonzero_of_holomorphic_dim_one b ζ hζ p hp hVpos)
    (trace_nonzero_of_holomorphic_dim_one b ζ hζ q hq hWpos) g
  have hCmp := compactPeriodCupForm_pullback_scaled b hp hq (TopCat.isoOfHomeo g).hom r hTr
  let N := (W.pureBettiSubspace 0 1 ⊓ S).comap S.subtype
  let M := (V.pureBettiSubspace 0 1 ⊓ R).comap R.subtype
  have hN : Module.finrank ℂ N = 5 :=
    (Submodule.comapSubtypeEquivOfLe
      (show W.pureBettiSubspace 0 1 ⊓ S ≤ S from inf_le_right)).finrank_eq.trans hWneg
  have hM : Module.finrank ℂ M = 5 :=
    (Submodule.comapSubtypeEquivOfLe
      (show V.pureBettiSubspace 0 1 ⊓ R ≤ R from inf_le_right)).finrank_eq.trans hVneg
  let qS (x : S) := (compactPeriodCupForm b q hq x.val x.val).re
  let qR (x : R) := (compactPeriodCupForm b p hp x.val x.val).re
  have hS : ∀ x ∈ N, x ≠ 0 → qS x < 0 := fun x hx hn =>
    compactPeriodCupForm_negative b q hq x.val hx.1 (fun h => hn (Subtype.ext h))
  have hR : ∀ x ∈ M, x ≠ 0 → qR x < 0 := fun x hx hn =>
    compactPeriodCupForm_negative b p hp x.val hx.1 (fun h => hn (Subtype.ext h))
  have hDim : Module.finrank ℂ R < Module.finrank ℂ N + Module.finrank ℂ M := by
    rw [show Module.finrank ℂ R = 6 from hRef, hN,hM]
    decide
  let : FiniteDimensional ℂ R := FiniteDimensional.of_finrank_pos (hRef.symm ▸ (by decide : 0 < 6))
  let : FiniteDimensional ℂ S := FiniteDimensional.of_finrank_pos (hMoved.symm ▸ (by decide : 0 < 6))
  have hScale (x : S) : qR (e x) = r * qS x := by
    have he : (e x).val = Functor.singularCohomologyPullback C (TopCat.isoOfHomeo g).hom 1 x.val := rfl
    change (compactPeriodCupForm b p hp (e x).val (e x).val).re =
      r * (compactPeriodCupForm b q hq x.val x.val).re
    rw [he]
    have h := congrArg Complex.re (hCmp x.val x.val)
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  exact ⟨r,scale_pos_of_negative_dimensions qS qR N M hDim hS hR e r hr hScale,hCmp⟩

#print axioms compactPeriodInverseEigenMarkingEquiv
#print axioms compactPeriodCupForm_positive_scale_of_marking

end

end MumfordUpstream.CyclicPeriodCompactCurve

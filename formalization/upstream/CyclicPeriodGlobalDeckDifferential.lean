import MumfordUpstream.CyclicPeriodGenericDeckDifferentials
import MumfordUpstream.AlgebraicOneFormPullback

/-! Equivariance of the meromorphic image of genuine global one-forms. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.AlgebraicOneFormPullback MumfordUpstream.CubicProjectiveExteriorSections
open scoped KaehlerDifferential

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem exteriorOneEquiv_formsMap (A B : CommAlgCat ℂ) (r : A ⟶ B)
    (w : ⋀[A]^1 Ω[A⁄ℂ]) :
    exteriorPower.oneEquiv B Ω[B⁄ℂ] (formsMap r 1 w) =
      kaehlerChartPullback r.hom (exteriorPower.oneEquiv A Ω[A⁄ℂ] w) := by
  let v := exteriorPower.oneEquiv A Ω[A⁄ℂ] w
  have h : exteriorPower.ιMulti A 1 (fun _ => v) = w := by
    apply (exteriorPower.oneEquiv A Ω[A⁄ℂ]).injective
    simp only [exteriorPower.oneEquiv_ιMulti]
    rfl
  rw [← h, formsMap_mk]
  simp only [exteriorPower.oneEquiv_ιMulti]
  rfl

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => compactPeriodOver b p hp
local notation "M" => Exterior.ModuleSheaf.exteriorFormsModuleSheaf X 1

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

/-- Pullback by the actual deck morphism on global algebraic one-forms. -/
def periodGlobalOneForm_deck (s : Γ(M, ⊤)) : Γ(M, ⊤) :=
  exteriorPullback (compactPeriodDeckOver b p hp ζ hζ).hom ⊤ s

/-- The morphism of the compact curves and the Kummer field action
give the same operation on actual global algebraic differentials. -/
theorem periodGlobalOneForm_meromorphic_deck (s : Γ(M, ⊤)) :
    let z := algebraMap ℂ (RatFunc ℂ) ζ
    let hz : z ^ b.coverDegree = 1 := by simp [z, ← map_pow, hζ]
    letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    periodGlobalOneForm_meromorphic b p hp (periodGlobalOneForm_deck b p hp ζ hζ s) =
      deckDifferential b p z hz (periodGlobalOneForm_meromorphic b p hp s) := by
  let z := algebraMap ℂ (RatFunc ℂ) ζ
  have hz : z ^ b.coverDegree = 1 := by simp [z, ← map_pow, hζ]
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := (compactPeriodDeckOver b p hp ζ hζ).hom
  let S := M
  let F := periodFiniteChart b p hp
  let U := F.overlap
  let V := f.left ⁻¹ᵁ U
  let W := periodGlobalOneForm_deck b p hp ζ hζ s
  let H := periodGlobalOneForm_has_common_meromorphicRepresentative b p hp s
  let a := F.overlapRawForm H.choose H.choose_spec.choose false
  have hU : nativeExteriorSection X 1 U a =
      S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
    change nativeExteriorSection X 1 F.overlap a = _
    rw [← F.localForm_restrict, ← H.choose_spec.choose_spec.1 false,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  let φ := Algebraic.Sheaves.sectionPullback f U
  let a' := formsMap (CommAlgCat.ofHom φ) 1 a
  have hV : nativeExteriorSection X 1 V a' =
      S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op W := by
    have hN := exteriorPullback_raw f U a
    change exteriorPullback f U (nativeExteriorSection X 1 U a) =
      nativeExteriorSection X 1 V a' at hN
    rw [hU] at hN
    exact hN.symm.trans (exteriorPullback_restrict f (homOfLE (le_top : U ≤ ⊤)) s).symm
  have r := periodGlobalOneForm_meromorphic_eq_of_raw b p hp s F.generic_mem_overlap a hU
  have r' := periodGlobalOneForm_meromorphic_eq_of_raw b p hp W
    (compactPeriodDeck_generic_mem_preimage ζ hζ F.generic_mem_overlap) a' hV
  have e := genericRawOneForm_deck ζ hζ F.generic_mem_overlap a
  let g := (compactPeriodDeckField b p ζ hζ).restrictScalars ℂ
  let R := CommAlgCat.of ℂ (CurveField b p)
  let x := formsMap (PeriodFiniteChart.genericSections (hp := hp) F.generic_mem_overlap) 1 a
  let o := exteriorPower.oneEquiv (CurveField b p) Ω[CurveField b p⁄ℂ]
  have hr : periodGlobalOneForm_meromorphic b p hp W = kaehlerChartPullback g.toAlgHom
      (periodGlobalOneForm_meromorphic b p hp s) :=
    r'.symm.trans ((congrArg o e).trans
      ((exteriorOneEquiv_formsMap R R (CommAlgCat.ofHom g.toAlgHom) x).trans
        (congrArg (kaehlerChartPullback g.toAlgHom) r)))
  change periodGlobalOneForm_meromorphic b p hp W = deckDifferential b p z hz _
  rw [hr]
  let v := periodGlobalOneForm_meromorphic b p hp s
  have hv : curveDifferentialCoordinate b p v • dt b p = v := by
    apply (curveDifferentialCoordinate b p).injective
    rw [map_smul, curveDifferentialCoordinate_dt, smul_eq_mul, mul_one]
  change kaehlerChartPullback g.toAlgHom v = deckDifferential b p z hz v
  rw [← hv, kaehlerChartPullback_smul, deckDifferential_smul]
  congr 1
  exact (kaehlerChartPullback_D g.toAlgHom _).trans (deckDifferential_D b p z hz _).symm

#print axioms periodGlobalOneForm_meromorphic_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve

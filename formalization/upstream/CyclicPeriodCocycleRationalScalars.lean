import MumfordUpstream.CyclicPeriodCompactCocycleEvaluation
import OAI.AlgebraicTopology.Cohomology.Singular.Chains
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

/-! Restricting coefficients from complex to rational scalars keeps the
literal complex value of each singular simplex and the canonical Betti class. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory CategoryTheory.Limits Opposite Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Simplicial

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℂ
private abbrev G := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
private abbrev mapped (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) :=
  (G.mapHomologicalComplex (.up ℕ)).obj K
private abbrev cochainIso (X : TopCat.{0}) :=
  Chains.singularCochainsRestrictScalarsIso (algebraMap ℚ ℂ) C X

/-- The coefficient restriction is the pinned cochain isomorphism on
the original ordinary singular cocycle, viewed with rational scalars. -/
def singularCocycle_restrictRationalScalars (X : TopCat.{0}) (n : ℕ)
    (c : Representatives.singularCocycles C X n) : Representatives.singularCocycles Q X n :=
  RepresentativesNaturality.cochainCocycleMap (cochainIso X).hom n ⟨c.val,c.property⟩

private theorem cochainIso_evaluation (X : TopCat.{0}) (n : ℕ) (s : Basic.singularSimplices X n) :
    ((cochainIso X).hom).f n ≫ Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) Q s =
      G.map (Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) C s) := by
  let S := TopCat.toSSet.obj X
  have h := ι_comp_sigmaComparison G.op (fun _ : S _⦋n⦌ => op C) s
  change ((sigmaComparison G.op (fun _ : S _⦋n⦌ => op C)).unop) ≫
      (S.ιChainComplex (R := op Q) s).unop = G.map (S.ιChainComplex (R := op C) s).unop
  exact congrArg Quiver.Hom.unop h

/-- The actual value on every literal simplex is unchanged. -/
theorem singularCocycle_restrictRationalScalars_evaluation (X : TopCat.{0}) (n : ℕ)
    (c : Representatives.singularCocycles C X n) (s : Basic.singularSimplices X n) :
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) Q s
      (singularCocycle_restrictRationalScalars X n c).val =
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) C s c.val :=
  ConcreteCategory.congr_hom (cochainIso_evaluation X n s) c.val

private theorem mappedHomologyπ (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (n : ℕ) :
    (mapped K).homologyπ n ≫ ((K.sc n).mapHomologyIso G).hom =
      ((K.sc n).mapCyclesIso G).hom ≫ G.map (K.homologyπ n) := by
  change ((K.sc n).map G).homologyπ ≫ ((K.sc n).mapHomologyIso G).hom =
    ((K.sc n).mapCyclesIso G).hom ≫ G.map ((K.sc n).homologyπ)
  let h := (K.sc n).homologyData.left
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq h G,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq h G]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc,ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,Category.assoc]
  change (h.map G).cyclesIso.hom ≫ G.map h.π ≫ G.map h.homologyIso.inv = _
  rw [← Functor.map_comp,ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,Functor.map_comp]

private theorem mappedCochainClass (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (n : ℕ)
    (c : Representatives.cochainCocycles K n) :
    ((K.sc n).mapHomologyIso G).hom
      (Representatives.cochainClass (mapped K) n ⟨c.val,c.property⟩) =
    Representatives.cochainClass K n c := by
  let r : Representatives.cochainCocycles (mapped K) n := ⟨c.val,c.property⟩
  let a := (K.sc n).moduleCatCyclesIso.inv c
  let v := ((mapped K).sc n).moduleCatCyclesIso.inv r
  have hv : ((K.sc n).mapCyclesIso G).hom v = a := by
    apply (ModuleCat.mono_iff_injective (G.map (K.iCycles n))).mp inferInstance
    have h := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (K.sc n) G) v
    change (G.map (K.iCycles n)) (((K.sc n).mapCyclesIso G).hom v) =
      ((mapped K).iCycles n) v at h
    have hv' : ((mapped K).iCycles n) v = r.val :=
      ConcreteCategory.congr_hom (((mapped K).sc n).moduleCatCyclesIso_inv_iCycles) r
    have ha : (G.map (K.iCycles n)) a = c.val :=
      ConcreteCategory.congr_hom ((K.sc n).moduleCatCyclesIso_inv_iCycles) c
    exact h.trans (hv'.trans ha.symm)
  change ((K.sc n).mapHomologyIso G).hom (Representatives.cochainClass (mapped K) n r) = _
  rw [Representatives.cochainClass_eq_homologyπ]
  have h := ConcreteCategory.congr_hom (mappedHomologyπ K n) v
  change ((K.sc n).mapHomologyIso G).hom ((mapped K).homologyπ n v) =
    (G.map (K.homologyπ n)) (((K.sc n).mapCyclesIso G).hom v) at h
  rw [hv] at h
  exact h.trans (Representatives.cochainClass_eq_homologyπ K n c).symm

/-- The rational-cochain class is the original complex Betti class under
the pinned scalar restriction comparison, without a choice of normalization. -/
theorem singularCocycle_restrictRationalScalars_class (X : TopCat.{0}) (n : ℕ)
    (c : Representatives.singularCocycles C X n) :
    (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) C X n).hom
      (Representatives.singularClass Q X n (singularCocycle_restrictRationalScalars X n c)) =
    Representatives.singularClass C X n c := by
  let K := Basic.singularCochains C X
  let f := cochainIso X
  let a : Representatives.cochainCocycles (mapped K) n := ⟨c.val,c.property⟩
  have hn := RepresentativesNaturality.cochainClass_naturality f.hom n a
  change ((K.sc n).mapHomologyIso G).hom
    (HomologicalComplex.homologyMap f.inv n
      (Representatives.cochainClass (Basic.singularCochains (G.obj C) X) n
        (RepresentativesNaturality.cochainCocycleMap f.hom n a))) = _
  rw [← hn]
  have he : (HomologicalComplex.homologyMap f.inv n)
      (HomologicalComplex.homologyMap f.hom n (Representatives.cochainClass (mapped K) n a)) =
      Representatives.cochainClass (mapped K) n a := by
    rw [← ConcreteCategory.comp_apply,← HomologicalComplex.homologyMap_comp,
      f.hom_inv_id,HomologicalComplex.homologyMap_id]
    rfl
  rw [he]
  exact mappedCochainClass K n c

variable {b : CoverType} {p : IncidenceIndex → ℂ} {X : TopCat.{0}}

/-- The chart-level primitive identity is invariant under changing the
scalar ring of the chain evaluation from complex to rational. -/
theorem RestrictsToPeriodPrimitives.restrictRationalScalars
    (j : TopCat.of (unbranchedCover b p) ⟶ X) (c : Representatives.singularCocycles C X 1)
    (q : ℂ → ℂ) (h : RestrictsToPeriodPrimitives (R := ℂ) j c q) :
    RestrictsToPeriodPrimitives (R := ℚ) j (singularCocycle_restrictRationalScalars X 1 c) q := by
  intro D F hF γ hγ
  have hVal : periodPathCocycleValue (R := ℚ) j (singularCocycle_restrictRationalScalars X 1 c) γ =
      periodPathCocycleValue (R := ℂ) j c γ := by
    let S := TopCat.toSSet.obj X
    let s : Basic.singularSimplices X 1 := TopCat.toSSetObj₁Equiv.symm (γ ≫ j)
    let cQ := singularCocycle_restrictRationalScalars X 1 c
    exact (ChainDual.degreewiseChainDualEquiv_simplex S Q cQ.val s).trans
      ((singularCocycle_restrictRationalScalars_evaluation X 1 c s).trans
        (ChainDual.degreewiseChainDualEquiv_simplex S C c.val s).symm)
  exact hVal.trans (h D F hF γ hγ)

#print axioms singularCocycle_restrictRationalScalars_evaluation
#print axioms singularCocycle_restrictRationalScalars_class
#print axioms RestrictsToPeriodPrimitives.restrictRationalScalars

end

end Mumford.CyclicPeriodField

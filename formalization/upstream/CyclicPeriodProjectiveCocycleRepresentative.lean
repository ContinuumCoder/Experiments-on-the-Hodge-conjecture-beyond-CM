import OAI.AlgebraicTopology.DeRham.Comparison.Projective
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.Cohomology.Singular.Formulas

/-! The projective comparison class has an ordinary singular representative
whose restriction is the literal smooth-simplex integration cochain. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Analysis.DifferentialForms.Manifold
open scoped Simplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.of ℂ ℂ

private theorem simplicialPullback_surjective_of_injective {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (hf : Function.Injective (f.app (op ⦋n⦌))) :
    Function.Surjective ((Functor.simplicialPullback C f).f n) := by
  intro a
  let g : T _⦋n⦌ → ℂ := Function.extend (f.app (op ⦋n⦌))
    ((Coefficients.degreewiseFunctionIso S C n).hom a) (fun _ => 0)
  let e := Coefficients.degreewiseFunctionIso T C n
  refine ⟨e.inv g,?_⟩
  apply (Coefficients.degreewiseFunctionIso S C n).toLinearEquiv.injective
  funext s
  change (Coefficients.degreewiseFunctionIso S C n).hom ((Functor.simplicialPullback C f).f n (e.inv g)) s = _
  rw [Formulas.degreewiseFunctionIso_pullback]
  have h : e.hom (e.inv g) = g := ConcreteCategory.congr_hom e.inv_hom_id g
  change (e.hom (e.inv g)) (f.app (op ⦋n⦌) s) = _
  rw [h]
  exact hf.extend_apply _ _ s

private theorem bettiRestrictionCochain_surjective (V : IntegralProjectiveVariety) (n : ℕ) :
    Function.Surjective (V.bettiRestrictionCochain.f n) :=
  simplicialPullback_surjective_of_injective
    (ManifoldSmooth.manifoldSmoothInclusion V.analyticModel V.analyticSpace) n
    Subtype.val_injective

/-- Correct an ordinary Betti cocycle by a genuine ordinary coboundary so that
its restriction agrees exactly with integration on smooth simplices. This is
a representative of the specified projective de Rham comparison class. -/
theorem exists_projectiveBettiCocycle_restrictingToIntegration (V : IntegralProjectiveVariety) (n : ℕ)
    (ω : ManifoldDeRham.manifoldClosedForms V.analyticModel V.analyticSpace (n+1)) :
    ∃ c : Representatives.singularCocycles C (schemePointSpace V.toOver) (n+1),
      Representatives.singularClass C (schemePointSpace V.toOver) (n+1) c =
        (V.deRhamBettiIso (n+1)).hom (V.deRhamClass (n+1) ω) ∧
      (V.bettiRestrictionCochain.f (n+1)) c.val =
        (SmoothSimplexClass.smoothSimplexIntegrationCocycle V.analyticModel V.analyticSpace (n+1) ω).val := by
  let K := Basic.singularCochains C (schemePointSpace V.toOver)
  let L := V.smoothSingularComplex
  let f := V.bettiRestrictionCochain
  let b := (V.deRhamBettiIso (n+1)).hom (V.deRhamClass (n+1) ω)
  let z := SmoothSimplexClass.smoothSimplexIntegrationCocycle V.analyticModel V.analyticSpace (n+1) ω
  obtain ⟨c,hc⟩ := Representatives.cochainClass_surjective K (n+1) b
  let c' := RepresentativesNaturality.cochainCocycleMap f (n+1) c
  have hEqual : Representatives.cochainClass L (n+1) c' = Representatives.cochainClass L (n+1) z := by
    rw [← RepresentativesNaturality.cochainClass_naturality, hc]
    exact V.deRhamBettiIso_formClass (n+1) ω
  obtain ⟨a,ha⟩ := (Representatives.cochainClass_eq_iff_exists_succ L n c' z).mp hEqual
  obtain ⟨u,hu⟩ := bettiRestrictionCochain_surjective V n a
  let w : Representatives.cochainCocycles K (n+1) := ⟨c.val-(K.d n (n+1)) u, by
    rw [Representatives.mem_cochainCocycles_iff,map_sub]
    have hcz := (Representatives.mem_cochainCocycles_iff K (n+1) c.val).mp c.property
    have hz : (K.d (n+1) (n+1+1)) ((K.d n (n+1)) u) = 0 :=
      ConcreteCategory.congr_hom (K.d_comp_d n (n+1) (n+1+1)) u
    rw [hcz,hz,sub_zero]⟩
  have hw : Representatives.cochainClass K (n+1) w = Representatives.cochainClass K (n+1) c := by
    apply (Representatives.cochainClass_eq_iff_exists_succ K n w c).mpr
    refine ⟨-u,?_⟩
    change (K.d n (n+1)) (-u) = c.val-(K.d n (n+1)) u-c.val
    rw [map_neg]
    abel
  refine ⟨w,?_,?_⟩
  · exact hw.trans hc
  · change (f.f (n+1)) (c.val-(K.d n (n+1)) u) = z.val
    rw [map_sub]
    have h := ConcreteCategory.congr_hom (f.comm n (n+1)) u
    change (L.d n (n+1)) ((f.f n) u) = (f.f (n+1)) ((K.d n (n+1)) u) at h
    rw [← h]
    change (f.f n) u = a at hu
    rw [hu,ha]
    change c'.val - (c'.val - z.val) = z.val
    abel

#print axioms exists_projectiveBettiCocycle_restrictingToIntegration

end

end MumfordUpstream.CyclicPeriodCompactCurve

import MumfordUpstream.CubicBranchAnalyticCorrections

/-! A jointly holomorphic correction that is quadratic along each
fiber is a relative analytic chart at the parameter section. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter Topology
open Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem relative_fderiv_at_section
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × E → E) (s : ℂ) (ha : DifferentiableAt ℂ f (s,0))
    (hBase : (fun t : ℂ => f (t,0)) =ᶠ[𝓝 s] fun _ => 0)
    (hFibre : HasFDerivAt (fun x : E => f (s,x)) (ContinuousLinearMap.id ℂ E) 0) :
    fderiv ℂ f (s,0) = ContinuousLinearMap.snd ℂ ℂ E := by
  let L := fderiv ℂ f (s,0)
  let i := ContinuousLinearMap.inl ℂ ℂ E
  let j := ContinuousLinearMap.inr ℂ ℂ E
  have hi : HasFDerivAt (fun t : ℂ => f (t,0)) (L.comp i) s :=
    ha.hasFDerivAt.comp s i.hasFDerivAt
  have i0 : HasFDerivAt (fun t : ℂ => f (t,0)) 0 s :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : E) s).congr_of_eventuallyEq hBase
  have hI : L.comp i = 0 := hi.fderiv.symm.trans i0.fderiv
  have hj : HasFDerivAt (fun x : E => (s,x)) j 0 := by
    have he : j = (0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E) := by
      apply ContinuousLinearMap.ext
      intro y
      rfl
    rw [he]
    exact (hasFDerivAt_const s (0 : E)).prodMk (hasFDerivAt_id (0 : E))
  have hJ : L.comp j = ContinuousLinearMap.id ℂ E :=
    (ha.hasFDerivAt.comp 0 hj).fderiv.symm.trans hFibre.fderiv
  apply ContinuousLinearMap.ext
  intro z
  change L z = z.2
  have hz : z = i z.1 + j z.2 := by rcases z with ⟨a,b⟩; simp [i,j]
  calc
    L z = (L.comp i) z.1 + (L.comp j) z.2 := by
      change L z = L (i z.1) + L (j z.2)
      rw [← map_add, ← hz]
    _ = z.2 := by rw [hI,hJ,ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,zero_add]

/-- At a point of the parameter section a jointly analytic, fibre-tangent
identity gives a genuine analytic inverse in the same product coordinates. -/
theorem exists_relativeAnalyticChart_of_fibre_tangent_identity
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ × E → E) (s : ℂ) (ha : AnalyticAt ℂ f (s,0))
    (hBase : (fun t : ℂ => f (t,0)) =ᶠ[𝓝 s] fun _ => 0) (hf0 : f (s,0) = 0)
    (hFibre : HasFDerivAt (fun x : E => f (s,x)) (ContinuousLinearMap.id ℂ E) 0) :
    ∃ U : OpenPartialHomeomorph (ℂ × E) (ℂ × E), (s,0) ∈ U.source ∧ (s,0) ∈ U.target ∧
      (U : ℂ × E → ℂ × E) = (fun w => (w.1,f w)) ∧ AnalyticAt ℂ (U.symm : ℂ × E → ℂ × E) (s,0) := by
  let G : ℂ × E → ℂ × E := fun w => (w.1, f w)
  have hG : AnalyticAt ℂ G (s,0) := (analyticAt_fst (p := (s, 0))).prod ha
  have hG0 : G (s,0) = (s,0) := Prod.ext rfl hf0
  have hD := relative_fderiv_at_section f s ha.differentiableAt hBase hFibre
  have hder : HasFDerivAt G
      (ContinuousLinearEquiv.refl ℂ (ℂ × E) : (ℂ × E) →L[ℂ] (ℂ × E)) (s,0) := by
    have h := (ContinuousLinearMap.fst ℂ ℂ E).hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt
    rw [hD] at h
    have he : (ContinuousLinearEquiv.refl ℂ (ℂ × E) : (ℂ × E) →L[ℂ] (ℂ × E)) =
        (ContinuousLinearMap.fst ℂ ℂ E).prod (ContinuousLinearMap.snd ℂ ℂ E) := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [he]
    exact h
  let hω : ContDiffAt ℂ ω G (s,0) := hG.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let U := hω.toOpenPartialHomeomorph G hder hn
  refine ⟨U,hω.mem_toOpenPartialHomeomorph_source hder hn,?_ ,rfl,?_⟩
  · simpa only [hG0] using hω.image_mem_toOpenPartialHomeomorph_target hder hn
  · change AnalyticAt ℂ (hω.localInverse hder hn) (s,0)
    simpa only [hG0] using (hω.to_localInverse hder hn).analyticAt

private theorem map_preserves_homogeneity {ι R T : Type*} [CommSemiring R] [CommSemiring T]
    (g : R →+* T) (P : MvPolynomial ι R) (d : ℕ) (h : P.IsHomogeneous d) :
    (P.map g).IsHomogeneous d := by
  intro e he
  have hcoeff : P.coeff e ≠ 0 := by
    intro hz
    exact he ((MvPolynomial.coeff_map g P e).trans (by rw [hz, map_zero]))
  exact h hcoeff

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- On the actual witness line the rational quadratic correction is a
relative holomorphic coordinate change around every section point. -/
theorem branchLine_correction_has_relative_chart
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (D : Fin 4 → BranchPolynomial (polynomialQuotientRing (fun s : S => branchLineFromWitness q s.val)))
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    ∃ D' : ℂ → Fin 4 → BranchPolynomial ℂ,
      (∀ s : S, ∀ i, D' s.val i =
        (D i).map (quotientEvaluation (fun u : S => branchLineFromWitness q u.val) s)) ∧
      ∀ s : S, ∃ U : OpenPartialHomeomorph (ℂ × Coordinates 5) (ℂ × Coordinates 5),
        (s.val,0) ∈ U.source ∧ (s.val,0) ∈ U.target ∧
        (U : ℂ × Coordinates 5 → ℂ × Coordinates 5) =
          (fun y => (y.1, correctionFive (D' y.1) y.2)) ∧
        AnalyticAt ℂ (U.symm : ℂ × Coordinates 5 → ℂ × Coordinates 5) (s.val,0) := by
  obtain ⟨D', hEq, ha⟩ := branchLine_correctionFive_has_analytic_extension (S := S) q D
  have hDeg (s : S) (i : Fin 4) : (D' s.val i).IsHomogeneous 2 := by
    let ev := quotientEvaluation (fun u : S => branchLineFromWitness q u.val) s
    have hm : ((D i).map ev).IsHomogeneous 2 :=
      map_preserves_homogeneity ev (D i) 2 (hD i)
    exact (hEq s i).symm ▸ hm
  have hZero (s : S) : correctionFive (D' s.val) 0 = 0 := correctionFive_zero _ (hDeg s)
  refine ⟨D',hEq,fun s => ?_⟩
  have hNear : (fun t : ℂ => correctionFive (D' t) 0) =ᶠ[𝓝 s.val] fun _ => 0 := by
    filter_upwards [hS.mem_nhds s.property] with t ht
    exact hZero ⟨t,ht⟩
  let f : ℂ × Coordinates 5 → Coordinates 5 := fun w => correctionFive (D' w.1) w.2
  have hAnalytic : AnalyticAt ℂ f (s.val, 0) := ha s 0
  have hDerivative : HasFDerivAt (fun x : Coordinates 5 => f (s.val, x))
      (ContinuousLinearMap.id ℂ (Coordinates 5)) 0 :=
    correctionFive_hasFDerivAt (D' s.val) (hDeg s)
  exact exists_relativeAnalyticChart_of_fibre_tangent_identity f s.val hAnalytic hNear (hZero s)
    hDerivative

#print axioms branchLine_correction_has_relative_chart

end
end MumfordUpstream.CubicAmbientTopology


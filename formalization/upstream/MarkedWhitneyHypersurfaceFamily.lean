import MumfordUpstream.ProjectiveAnalyticHypersurfacePresentation
import MumfordUpstream.StratifiedProductFiber

/-! A coordinate formulation of Whitney stratification for a proper
hypersurface family with finitely many marked singular sections. -/

namespace MumfordUpstream.MarkedWhitneyHypersurfaceFamily

open CategoryTheory Set Topology TopologicalSpace MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.StratifiedProductFiber
open MumfordUpstream.ProjectiveAnalyticHypersurfacePresentation
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {M : Type} [TopologicalSpace M] {m : ℕ} [ChartedSpace (Fin m → ℂ) M]

/-- A coordinate change within a genuine chart of the ambient atlas. -/
structure LocalCoordinates (ι : Type) [Fintype ι] where
  model : OpenPartialHomeomorph M (Fin m → ℂ)
  valid : model ∈ atlas (Fin m → ℂ) M
  linear : (Fin m → ℂ) ≃L[ℂ] (ι → ℂ)

private def LocalCoordinates.ambient {ι : Type} [Fintype ι]
    (c : LocalCoordinates (M := M) (m := m) ι) (x : ι → ℂ) : M :=
  c.model.symm (c.linear.symm x)

/-- Regular and singular charts for an analytic submersion equipped
with disjoint marked sections of its nonregular locus. -/
structure MarkedWhitneyCharts (S : Set ℂ) (X : Set (S × M)) {r : ℕ} (p : S → Fin r → M) : Prop where
  baseOpen : IsOpen S
  proper : IsProperMap (fun z : X => z.val.1)
  analytic : AnalyticLineHypersurface m S X
  sectionMaps (j : Fin r) : Continuous (fun s => p s j)
  disjoint (s : S) : Function.Injective (p s)
  sectionIn (s : S) (j : Fin r) : (s,p s j) ∈ X
  regular (s : S) (z : M) (hz : (s,z) ∈ X) (hReg : z ∉ range (p s)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : LocalCoordinates (M := M) (m := m) ι)
      (x : ι → ℂ) (i : ι) (U : OpenPartialHomeomorph (ℂ × (ι → ℂ)) (ℂ × (ι → ℂ))),
      c.ambient x = z ∧ c.linear.symm x ∈ c.model.target ∧ (s.val,x) ∈ U.source ∧
      AnalyticAt ℂ (U.symm : ℂ × (ι → ℂ) → ℂ × (ι → ℂ)) (U (s.val,x)) ∧
      ∀ (t : S) (y : ι → ℂ), (U (t.val,y)).1 = t.val ∧
        ((U (t.val,y)).2 i = 0 ↔ (t,c.ambient y) ∈ X)
  singular (j : Fin r) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (c : LocalCoordinates (M := M) (m := m) ι)
      (R : (ι → ℂ) ≃L[ℂ] (κ → ℂ)) (F : ℂ × (ι → ℂ) → ι → ℂ)
      (P : MvPolynomial κ (Polynomial ℂ)),
      PolynomialSectionWhitneyB S P ∧
      ∀ s : S, c.ambient (F (s.val,0)) = p s j ∧
        c.linear.symm (F (s.val,0)) ∈ c.model.target ∧
        (∀ x, AnalyticAt ℂ F (s.val,x)) ∧
        (∃ U : OpenPartialHomeomorph (ℂ × (ι → ℂ)) (ℂ × (ι → ℂ)),
          (s.val,0) ∈ U.source ∧ (U : ℂ × (ι → ℂ) → ℂ × (ι → ℂ)) = (fun w => (w.1,F w)) ∧
          AnalyticAt ℂ (U.symm : ℂ × (ι → ℂ) → ℂ × (ι → ℂ)) (s.val,F (s.val,0))) ∧
        ∀ x, parameterPolynomialEquation P (s.val,R x) = 0 ↔ (s,c.ambient (F (s.val,x))) ∈ X

def markedRegularSet {S : Set ℂ} {X : Set (S × M)} {r : ℕ} (p : S → Fin r → M) : Set X :=
  {z | z.val.2 ∉ range (p z.val.1)}

def markedProjection {S : Set ℂ} (X : Set (S × M)) : TopCat.of X ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩

/-- Thom's first isotopy lemma for a hypersurface stratified by its
regular part and finitely many section graphs. This is the local
version of Mather, Proposition 11.1, or Goresky–MacPherson, §1.5. -/
def ThomFirstIsotopyForMarkedHypersurfaces : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {m : ℕ} [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M]
    {S : Set ℂ} {X : Set (S × M)}
    {r : ℕ} (p : S → Fin r → M), MarkedWhitneyCharts (m := m) S X p →
      ∀ s : S, ∃ V : Opens (TopCat.of S), s ∈ V ∧
        Nonempty (StratifiedProductChart (markedProjection X) (markedRegularSet p) s V)

private def reindexNewtonCoordinates : (Coordinates 5) ≃L[ℂ] (NewtonVariable → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x ∘ newtonAnalyticIndex
      invFun := fun x => x ∘ newtonAnalyticIndex.symm
      left_inv := fun x => funext fun _ => by simp [Function.comp_apply]
      right_inv := fun x => funext fun _ => by simp [Function.comp_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def sectionPoint (q : CubicBranchParameter) {S : Set ℂ} (s : S) (j : Fin 2) : CompactAmbient :=
  movingSectionAmbientPoint (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma j

theorem cubicWitnessLine_markedWhitneyCharts
    (e : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, let t := branchLineFromWitness q s
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma)) :
    MarkedWhitneyCharts (m := 5) S (cubicWitnessLineTotal q S) (sectionPoint q) := by
  have hFirst (s : ℂ) (hs : s ∈ S) : Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    ⟨(hGood s hs).1,(hGood s hs).2.1⟩
  obtain ⟨hProper,⟨K,hWhitney,hCont,hNe,hIn⟩,hReg⟩ := branchLine_proper_WhitneyChart_data e hS q hGood
  refine ⟨hS,hProper,cubicWitnessLine_isAnalyticHypersurface q hFirst,hCont,?_,hIn,?_,?_⟩
  · intro s i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hNe s hij).elim
    · exact (hNe s hij.symm).elim
    · rfl
  · intro s z hz hZ
    obtain ⟨b,p,x,i,U,hX,hU,hI,hZer⟩ := hReg ⟨(s,z),hz⟩ hZ
    let c : LocalCoordinates (M := CompactAmbient) (m := 5) (ProjectivePatchIndex p) :=
      ⟨ambientAnalyticChart (b,p),mem_range_self _,modelToPatch p⟩
    refine ⟨_,inferInstance,c,x,i,U,?_,?_ ,hU,hI,fun t y => ?_⟩
    · simp only [c,LocalCoordinates.ambient,ambientAnalyticChart_symm_apply,ambientChartParametrization,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hX
    · rw [show c.model = ambientAnalyticChart (b,p) from rfl, ambientAnalyticChart_target]
      exact mem_univ _
    · simpa only [c,LocalCoordinates.ambient,ambientAnalyticChart_symm_apply,ambientChartParametrization,
        ContinuousLinearEquiv.apply_symm_apply] using hZer t y
  · intro j
    let c : LocalCoordinates (M := CompactAmbient) (m := 5) (Fin 5) :=
      ⟨ambientAnalyticChart finiteEChart,mem_range_self _,witnessAffineToAmbientModel.symm⟩
    refine ⟨Fin 5,NewtonVariable,inferInstance,inferInstance,c,reindexNewtonCoordinates,(K j).coordinate,
      (K j).equation,hWhitney j,fun s => ?_⟩
    refine ⟨?_,?_,(K j).analytic s,(K j).inverse s,fun x => ?_⟩
    · simp only [c,LocalCoordinates.ambient,ContinuousLinearEquiv.symm_symm,ambientAnalyticChart_symm_apply]
      rw [(K j).center]
      simp [sectionPoint,movingSectionAmbientPoint,movingSectionChart]
    · rw [show c.model = ambientAnalyticChart finiteEChart from rfl, ambientAnalyticChart_target]
      exact mem_univ _
    · change eval (x ∘ newtonAnalyticIndex) ((K j).equation.map (Polynomial.evalRingHom s.val)) = 0 ↔ _
      simpa only [c, LocalCoordinates.ambient, ContinuousLinearEquiv.symm_symm,ambientAnalyticChart_symm_apply,
        cubicWitnessLineTotal,mem_ofPred_eq]
        using (K j).equation_zero_iff s x

#print axioms cubicWitnessLine_markedWhitneyCharts

/-- Apply the first isotopy lemma to the actual proper Whitney
stratification witnessed by the regular and Newton charts. -/
theorem cubicWitnessLine_stratifiedProducts_of_Thom
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, let t := branchLineFromWitness q s
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma)) :
    ∀ s : S, ∃ V : Opens (TopCat.of S), s ∈ V ∧
      Nonempty (StratifiedProductChart (cubicWitnessLineProjectionMap q S)
        (markedRegularSet (sectionPoint q)) s V) := by
  let _ : T2Space CompactAmbient := compactAmbient_t2Space
  let _ : CompactSpace CompactAmbient := compactAmbient_compactSpace
  let _ : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let _ : SecondCountableTopology CompactAmbient := inferInstance
  exact iso (sectionPoint q) (cubicWitnessLine_markedWhitneyCharts e hS q hGood)

#print axioms cubicWitnessLine_stratifiedProducts_of_Thom

end
end MumfordUpstream.MarkedWhitneyHypersurfaceFamily

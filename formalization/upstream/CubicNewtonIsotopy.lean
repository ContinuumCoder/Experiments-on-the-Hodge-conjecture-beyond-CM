import MumfordUpstream.CubicHorizontalMotions
import MumfordUpstream.StratifiedProductsFromMarkedFlow
import MumfordUpstream.StratifiedProductChangeOfSpace

/-! The controlled Newton lifts trivialize the marked cubic family
over small rectangles of the certified parameter open. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set CategoryTheory TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.StratifiedProductFiber MumfordUpstream.CubicAmbientSeparation
open scoped Manifold ContDiff

noncomputable section

private abbrev M := ℂ × CompactAmbient
private abbrev A := cubicRealModel

private def emptyCubicMotion {q : CubicBranchParameter} {S : Set ℂ}
    (v : (x : M) → TangentSpace A x) (θ : ℂ) :
    MarkedLocalMotion (Prod.fst ∘ Subtype.val) (cubicWitnessMark q (S := S)) Subtype.val v θ where
  source := ∅
  isOpen_source := isOpen_empty
  time := 1
  time_pos := zero_lt_one
  motion x _ := x.val
  continuousOn_motion := (continuous_subtype_val.comp continuous_fst).continuousOn
  initial _ := rfl
  base_motion x _ _ := x.property.elim
  mark_motion _ _ _ := rfl
  integral_motion x _ := x.property.elim

set_option maxHeartbeats 5000000 in
theorem exists_cubicHorizontalCommonTime
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (s : S)
    (hGood : ∀ t ∈ S, let b := branchLineFromWitness q t
      Function.Injective b.points ∧ b.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients b.rows b.gamma) = range (movingSectionAmbientPoint b.rows b.gamma))
    (D : CubicMarkedCompactTube q S s) (θ : ℂ)
    (hCont : ∀ j, Continuous (fun t : S => sectionPoint q t j))
    (hp : IsProperMap (cubicWitnessAmbientBase (q := q) (S := S))) :
    ∃ v : (x : M) → TangentSpace A x,
      (∀ y : cubicWitnessAmbientSet q S, cubicWitnessMark q y = none →
        ContMDiffAt A A.tangent 1 (fun x => (⟨x,v x⟩ : TangentBundle A M)) y.val) ∧
      ∃ P : MarkedLocalMotion (Prod.fst ∘ Subtype.val) (cubicWitnessMark q) Subtype.val v θ,
        cubicWitnessAmbientBase ⁻¹' {s} ⊆ P.source := by
  classical
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  obtain ⟨v,hSmooth,hTangency,hAgree⟩ := exists_cubicHorizontalField hS q s hGood D θ hp
  refine ⟨v,hSmooth,?_⟩
  let K : Set (cubicWitnessAmbientSet q S) := cubicWitnessAmbientBase ⁻¹' {s}
  have hLoc (x : cubicWitnessAmbientSet q S) (hx : x ∈ K) :
      ∃ P : MarkedLocalMotion (Prod.fst ∘ Subtype.val) (cubicWitnessMark q) Subtype.val v θ,
        x ∈ P.source := by
    have hx' : x.val.1 = s.val := congrArg Subtype.val (show cubicWitnessAmbientBase x = s from hx)
    cases hm : cubicWitnessMark q x with
    | none => exact exists_cubicHorizontalMotion_at_regular hS q s hGood D θ hCont v x hx' hm (hSmooth x hm) hTangency
    | some j => exact exists_cubicHorizontalMotion_at_marked hS q s D θ v x hx' j hm hAgree
  let F (x : cubicWitnessAmbientSet q S) : MarkedLocalMotion (Prod.fst ∘ Subtype.val)
      (cubicWitnessMark q) Subtype.val v θ :=
    if hx : x ∈ K then (hLoc x hx).choose else emptyCubicMotion v θ
  exact exists_gluedMarkedLocalMotion _ _ _ v θ Subtype.val_injective cubicWitnessMark_eq_point
    hSmooth K (hp.isCompact_preimage isCompact_singleton) F (fun x hx => by
      rw [show F x = (hLoc x hx).choose from dite_eq_left hx]
      exact (hLoc x hx).choose_spec)

set_option maxHeartbeats 6500000 in
/-- The saturated product charts of the actual certified cubic family
follow directly from the analytic Newton equations. -/
theorem cubicWitnessLine_stratifiedProducts_from_newton
    (e : EyralOkaIsolatedNewtonWhitneyB)
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter)
    (hGood : ∀ t ∈ S, let b := branchLineFromWitness q t
      Function.Injective b.points ∧ b.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients b.rows b.gamma) = range (movingSectionAmbientPoint b.rows b.gamma)) :
    ∀ s : S, ∃ V : Opens (TopCat.of S), s ∈ V ∧
      Nonempty (StratifiedProductChart (cubicWitnessLineProjectionMap q S)
        (markedRegularSet (sectionPoint q)) s V) := by
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  have hGood' (t : ℂ) (ht : t ∈ S) : Function.Injective (branchLineFromWitness q t).points ∧
      (branchLineFromWitness q t).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    ⟨(hGood t ht).1,(hGood t ht).2.1⟩
  have hProper := cubicWitnessAmbientBase_isProperMap (branchLine_totalCubic_isProperMap q hGood')
  obtain ⟨_,_,hCont,_,_⟩ := branchLine_has_Whitney_sections e hS q hGood
  intro s
  obtain ⟨D⟩ := exists_cubicMarkedCompactTube hS q s e hGood'
  obtain ⟨v,hv,F,hF⟩ := exists_cubicHorizontalCommonTime hS q s hGood D 1 hCont hProper
  obtain ⟨w,hw,G,hG⟩ := exists_cubicHorizontalCommonTime hS q s hGood D Complex.I hCont hProper
  have he : Topology.IsOpenEmbedding (Subtype.val : S → ℂ) :=
    (⟨S,hS⟩ : Opens ℂ).isOpenEmbedding'
  obtain ⟨V,hV,⟨C⟩⟩ := exists_stratifiedProduct_of_markedLocalMotions (cubicWitnessAmbientProjectionMap q S)
    hProper s Subtype.val he (cubicWitnessMark q) Subtype.val
    Subtype.val_injective cubicWitnessMark_eq_point v w hv hw F G hF hG
  refine ⟨V,hV,⟨C.of_homeomorph (cubicWitnessAmbientHomeomorph q S) (fun _ => rfl) ?_⟩⟩
  intro x
  exact cubicWitnessMark_eq_none (cubicWitnessAmbientHomeomorph q S x)

#print axioms cubicWitnessLine_stratifiedProducts_from_newton

end
end MumfordUpstream.CubicAmbientTopology

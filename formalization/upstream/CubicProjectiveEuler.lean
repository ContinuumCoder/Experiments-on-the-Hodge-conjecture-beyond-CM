import Mumford.CoordinateCokernel
import MumfordUpstream.CubicProjectiveEulerComponents
import MumfordUpstream.CubicProjectiveKoszul
import MumfordUpstream.CubicProjectiveTensorUnit
import MumfordUpstream.CubicProjectiveVanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapCoverEquality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness
import OAI.AlgebraicGeometry.SheafCohomology.Exact
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ModuleCompositionEvaluation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TwistShiftIso

/-! # The twisted Euler cokernel on projective four-space

The projective coordinate sections give the map `𝒪(-2) → 𝒪(-1)^5`.
The map is monic and its actual scheme-module cokernel is acyclic.
This is the cokernel presentation of `T(-2)` in the tangent Euler
sequence, used to compute `Ω³(3)` by rank-four duality. -/

namespace MumfordUpstream.CubicProjectiveEuler

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open MumfordUpstream.CubicProjectiveKoszul MumfordUpstream.CubicProjectiveVanishing
open MumfordUpstream.CubicProjectiveEulerComponents
open MumfordUpstream.CubicProjectiveTensorUnit
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Module.SheafMonoidal.moduleMonoidalCategory X
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

private abbrev negTwo := projectiveFourSpaceTwist (-2)
private abbrev negOne := projectiveFourSpaceTwist (-1)

def negTwoBundle : Line.Bundles.LineBundle projectiveFourSpace where
  sheaf := negTwo
  locallyTrivial x := by
    obtain ⟨i, hi⟩ := chartCover.exists_mem x
    refine ⟨chart i, hi, ⟨?_⟩⟩
    exact ((Scheme.Modules.restrictFunctorIsoPullback (chart i).ι).symm.app negTwo) ≪≫
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 (-2)

abbrev twist := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence negTwoBundle).functor

def targetIso : twist.obj positiveBundle.sheaf ≅ negOne := by
  let I := IdealModule.idealModule (SpaceHyperplane.MvPolynomial.coordinateHyperplaneι (R := ℂ) (0 : Fin 5))
  change (negOne ⊗ I) ⊗ positiveBundle.sheaf ≅ negOne
  exact α_ negOne I positiveBundle.sheaf ≪≫
    (Iso.refl negOne ⊗ᵢ TwistShiftIso.MvPolynomial.coordinateHyperplaneBaseCancellationIso (R := ℂ) (0 : Fin 5)) ≪≫
    ρ_ negOne

def sourceIso : twist.obj (Line.Bundles.structureModule projectiveFourSpace) ≅ negTwo :=
  tensorStructureUnitIso negTwo

def eulerComponent (i : Fin 5) : negTwo ⟶ negOne :=
  sourceIso.inv ≫ twist.map (coordinateSection i) ≫ targetIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem eulerComponent_apply_pure (i k : Fin 5) (t : Γ(negTwo, chart i)) :
    let U := chart i
    let p := TensorSections.tensorSection negTwo
      (Line.Bundles.structureModule projectiveFourSpace) U t (1 : Γ(projectiveFourSpace, U))
    (eulerComponent k).val.app (op U) (sourceIso.hom.val.app (op U) p) =
      targetIso.hom.val.app (op U) ((𝟙 negTwo ⊗ₘ coordinateSection k).val.app (op U) p) := by
  have h : sourceIso.hom ≫ eulerComponent k =
      (𝟙 negTwo ⊗ₘ coordinateSection k) ≫ targetIso.hom := by
    calc
      _ = (twist.map (coordinateSection k)) ≫ targetIso.hom :=
        sourceIso.hom_inv_id_assoc (twist.map (coordinateSection k) ≫ targetIso.hom)
      _ = _ := congrArg (fun q => q ≫ targetIso.hom) (id_tensorHom negTwo (coordinateSection k)).symm
  exact ModuleCompositionEvaluation.module_comp_eq_apply _ _ _ _ h (chart i) _

set_option backward.isDefEq.respectTransparency false in
/-- The chart coordinate scale for the actual twisted Euler component
on the section obtained by tensoring with the unit. -/
theorem eulerComponent_pure_local_scale (i j : Fin 5) (t : Γ(negTwo, chart i)) :
    let U := chart i
    let p := TensorSections.tensorSection negTwo
      (Line.Bundles.structureModule projectiveFourSpace) U t (1 : Γ(projectiveFourSpace, U))
    let m := sourceIso.hom.val.app (op U) p
    (eulerComponent j).val.app (op U) m =
      (show Γ(projectiveFourSpace, U) from
        CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j) •
        (show Γ(negOne, U) from (eulerComponent i).val.app (op U) m) := by
  dsimp only
  rw [eulerComponent_apply_pure i j, eulerComponent_apply_pure i i]
  let a : Γ(projectiveFourSpace, chart i) :=
    CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j
  have h := congrArg (fun z => targetIso.hom.val.app (op (chart i)) z)
    (tensorCoordinateSection_local_scale negTwo i j t)
  exact h.trans ((targetIso.hom.val.app (op (chart i))).hom.map_smul a _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Euler row has normalized coordinates (X_j/X_i) on
the standard chart, with its (i)th entry giving the common frame. -/
theorem eulerComponent_local_scale (i j : Fin 5) (m : Γ(negTwo, chart i)) :
    (eulerComponent j).val.app (op (chart i)) m =
      (show Γ(projectiveFourSpace, chart i) from
        CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j) •
        (show Γ(negOne, chart i) from (eulerComponent i).val.app (op (chart i)) m) := by
  let p := TensorSections.tensorSection negTwo (Line.Bundles.structureModule projectiveFourSpace)
    (chart i) m (1 : Γ(projectiveFourSpace, chart i))
  have hm : sourceIso.hom.val.app (op (chart i)) p = m :=
    tensorStructureUnitIso_pure_section negTwo (chart i) m
  have h := eulerComponent_pure_local_scale i j m
  exact (congrArg (fun t => (eulerComponent j).val.app (op (chart i)) t) hm).symm.trans
    (h.trans (congrArg (fun t : Γ(negTwo, chart i) =>
      (show Γ(projectiveFourSpace, chart i) from
        CoordinateExtensions.MvPolynomial.coordinateHyperplaneLocalEquation (R := ℂ) i j) •
        (show Γ(negOne, chart i) from (eulerComponent i).val.app (op (chart i)) t)) hm))

abbrev eulerSummands : Fin 5 → projectiveFourSpace.Modules := fun _ => negOne

def twistedEulerMap : negTwo ⟶ ⨁ eulerSummands := biproduct.lift eulerComponent

theorem eulerComponent_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map (eulerComponent i)) := by
  let f := (chart i).ι
  have h := coordinateSection_pullback_isIso i
  have hTwist : IsIso ((twist ⋙ Scheme.Modules.pullback f).map (coordinateSection i)) := by
    apply (NatIso.isIso_map_iff (LineBundle.TensorPullbackFunctor.lineBundleTensorPullbackFunctorIso f negTwoBundle) _).mpr
    change IsIso ((LineBundle.TensorEquivalence.lineBundleTensorEquivalence (negTwoBundle.pullback f)).functor.map
      ((Scheme.Modules.pullback f).map (coordinateSection i)))
    let : IsIso ((Scheme.Modules.pullback f).map (coordinateSection i)) := h
    infer_instance
  let : IsIso ((Scheme.Modules.pullback f).map (twist.map (coordinateSection i))) := hTwist
  let P := Scheme.Modules.pullback f
  let t : twist.obj (Line.Bundles.structureModule projectiveFourSpace) ⟶ twist.obj positiveBundle.sheaf :=
    twist.map (coordinateSection i)
  let : IsIso (P.map t) := hTwist
  have hcomp : P.map (eulerComponent i) = P.map sourceIso.inv ≫ P.map t ≫ P.map targetIso.hom := by
    change P.map (sourceIso.inv ≫ t ≫ targetIso.hom) = _
    exact (P.map_comp _ _).trans (congrArg (fun q => P.map sourceIso.inv ≫ q) (P.map_comp t targetIso.hom))
  change IsIso (P.map (eulerComponent i))
  rw [hcomp]
  infer_instance

instance twistedEulerMap_mono : Mono twistedEulerMap where
  right_cancellation {_} g h e := by
    apply Module.MapCoverEquality.moduleMap_eq_of_pullback_cover chart chartCover.exists_mem
    intro i
    let P := Scheme.Modules.pullback (chart i).ι
    have hc : twistedEulerMap ≫ biproduct.π eulerSummands i = eulerComponent i := biproduct.lift_π _ _
    have hi : g ≫ eulerComponent i = h ≫ eulerComponent i := by
      rw [← hc, ← Category.assoc, ← Category.assoc, e]
    let : IsIso (P.map (eulerComponent i)) := eulerComponent_pullback_isIso i
    apply (cancel_mono (P.map (eulerComponent i))).mp
    simpa only [Functor.map_comp] using congrArg P.map hi

/-- The actual scheme-module cokernel of the twisted coordinate Euler map. -/
def twistedEulerCokernel := cokernel twistedEulerMap

private theorem eulerMiddle_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H (⨁ eulerSummands) n) := by
  let F := AffineH.Projective.zariskiFunctor projectiveFourSpace n
  change Subsingleton (F.obj (⨁ eulerSummands))
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply (IsZero.iff_id_eq_zero _).mpr
  have hz (i : Fin 5) : IsZero (F.obj (eulerSummands i)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (projectiveFourSpace_twist_acyclic (-1) (by norm_num) (by norm_num) n)
  rw [← F.map_id, ← biproduct.total, F.map_sum]
  exact Finset.sum_eq_zero (fun i _ => by
    rw [F.map_comp, (hz i).eq_of_tgt (F.map (biproduct.π eulerSummands i)) 0, zero_comp])

theorem twistedEulerCokernel_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H twistedEulerCokernel n) := by
  let S := ShortComplex.mk twistedEulerMap (cokernel.π twistedEulerMap) (cokernel.condition twistedEulerMap)
  have hs : S.ShortExact := ⟨ShortComplex.cokernelSequence_exact twistedEulerMap⟩
  let F := UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf projectiveFourSpace
  have hS := hs.map_of_exact F
  let : Subsingleton (Sheaf.H (S.map F).X₂ n) := eulerMiddle_acyclic n
  let : Subsingleton (Sheaf.H (S.map F).X₁ (n + 1)) := projectiveFourSpace_O_neg_two_acyclic (n + 1)
  change Subsingleton (Sheaf.H (S.map F).X₃ n)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Exact.CategoryTheory.Sheaf.H.longSequence_exact₃_explicit hS n (n + 1) rfl x
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact hy.symm

private def negOnePullbackFrame (i : Fin 5) :
    (Scheme.Modules.pullback (chart i).ι).obj negOne ≅ SheafOfModules.unit (chart i).toScheme.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorIsoPullback (chart i).ι).symm.app negOne) ≪≫
    TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 (-1)

/-- Restriction of the actual Euler cokernel to a standard chart is a free
module sheaf indexed by the four remaining coordinates. -/
def twistedEulerCokernel_chartFreeIso (i : Fin 5) :
    (Scheme.Modules.pullback (chart i).ι).obj twistedEulerCokernel ≅
      SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) {j : Fin 5 // j ≠ i} := by
  let F := Scheme.Modules.pullback (chart i).ι
  let : F.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    exact Functor.additive_of_preservesBinaryBiproducts F
  let Q := F.mapBiproduct eulerSummands
  let f := F.map twistedEulerMap ≫ Q.hom
  have hQ : Q.hom ≫ biproduct.π (F.obj ∘ eulerSummands) i = F.map (biproduct.π eulerSummands i) :=
    Functor.biproductComparison_π F eulerSummands i
  have hi : f ≫ biproduct.π (F.obj ∘ eulerSummands) i = F.map (eulerComponent i) := by
    change (F.map twistedEulerMap ≫ Q.hom) ≫ _ = _
    rw [Category.assoc, hQ, ← F.map_comp, twistedEulerMap, biproduct.lift_π]
  let : IsIso (f ≫ biproduct.π (F.obj ∘ eulerSummands) i) := by
    rw [hi]
    exact eulerComponent_pullback_isIso i
  let G : {j : Fin 5 // j ≠ i} → (chart i).toScheme.Modules := fun _ => SheafOfModules.unit _
  let : HasBiproduct G := by infer_instance
  exact PreservesCokernel.iso F twistedEulerMap ≪≫
    (cokernelCompIsIso (F.map twistedEulerMap) Q.hom).symm ≪≫
    Mumford.CoordinateCokernel.cokernelIsoOtherSummands (F.obj ∘ eulerSummands) f i ≪≫
    biproduct.mapIso (g := G) (fun _ => negOnePullbackFrame i) ≪≫ biproduct.isoCoproduct G

#print axioms twistedEulerMap_mono
#print axioms eulerComponent_pure_local_scale
#print axioms eulerComponent_local_scale
#print axioms twistedEulerCokernel_acyclic
#print axioms twistedEulerCokernel_chartFreeIso

end

end MumfordUpstream.CubicProjectiveEuler

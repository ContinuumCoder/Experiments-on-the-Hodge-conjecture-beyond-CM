import MumfordUpstream.CubicNewtonRelaxedGlobalSections
import MumfordUpstream.AffineFlatModuleSections
import MumfordUpstream.IdealRegularPairLinearMaps
import Mumford.CubicToricBlowupProper

/-! The actual relaxed top coefficient over a flat affine Newton
base change is the extended ideal of the centre. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Mumford.Cubic.Toric
open MumfordUpstream.AffineFlatModuleCohomology
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsFunctor
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev X := witnessNewtonScheme
private abbrev A := NewtonAmbientRing
private abbrev S := ambientNewtonSpace
private abbrev R := Γ(S,⊤)
private abbrev e : R ≃+* A := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
private abbrev m := RingHom.ker (MvPolynomial.constantCoeff (R := ℂ) (σ := Fin 5))

abbrev newtonCentreGlobalIdeal : Ideal R := m.comap e.toRingHom

private def centreIdealEquiv : newtonCentreGlobalIdeal ≃ m where
  toFun x := ⟨e x.val,x.property⟩
  invFun x := ⟨e.symm x.val,by change e (e.symm x.val) ∈ m; rw [e.apply_symm_apply]; exact x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

private theorem coefficientScalar (r : R) :
    newtonBaseSectionRingMap (⊤ : X.Opens) (e r) = witnessNewtonToAmbient.appTop r := by
  have ht : witnessNewtonToAmbient.appLE ⊤ ⊤ le_top = witnessNewtonToAmbient.appTop :=
    witnessNewtonToAmbient.appLE_eq_app
  change witnessNewtonToAmbient.appLE ⊤ ⊤ le_top (e.symm (e r)) = witnessNewtonToAmbient.appTop r
  exact (ConcreteCategory.congr_hom ht _).trans
    (congrArg witnessNewtonToAmbient.appTop (e.symm_apply_apply r))

/-- The Newton global ordinary numerator ideal in the literal affine
base ring. -/
def newtonDoublePoleGlobalIdealEquiv :
    newtonCentreGlobalIdeal ≃ₗ[R] (coefficientGlobalSectionsFunctor witnessNewtonToAmbient.appTop.hom).obj
      doublePoleCoefficient := by
  let E := doublePoleSectionLinearEquiv
  refine { __ := centreIdealEquiv.trans E.toEquiv, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    show E (centreIdealEquiv (x+y)) = E (centreIdealEquiv x) + E (centreIdealEquiv y)
    rw [← map_add]
    apply congrArg E
    exact Subtype.ext (map_add e x.val y.val)
  · intro r x
    have hx : centreIdealEquiv (r • x) = (e r) • centreIdealEquiv x :=
      Subtype.ext (map_mul e r x.val)
    change E (centreIdealEquiv (r • x)) =
      X.presheaf.map (𝟙 (op ⊤)) (witnessNewtonToAmbient.appTop r) • E (centreIdealEquiv x)
    have hid := ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤))
      (witnessNewtonToAmbient.appTop r)
    calc
      _ = E (e r • centreIdealEquiv x) := congrArg E hx
      _ = e r • E (centreIdealEquiv x) := E.map_smul (e r) (centreIdealEquiv x)
      _ = _ := congrArg (fun z : Γ(X, ⊤) => z • E (centreIdealEquiv x)) ((coefficientScalar r).trans hid.symm)

/-- The isomorphism with the extended centre ideal takes arbitrary
actual global top sections on the common affine scheme. -/
def newtonDoublePoleFlatIdealEquiv {T Y : Scheme.{0}} [IsAffine T]
    {a : Y ⟶ X} {b : Y ⟶ T} {g : T ⟶ S} [Flat g] (H : IsPullback a b witnessNewtonToAmbient g) :
    (coefficientGlobalSectionsFunctor b.appTop.hom).obj ((Scheme.Modules.pullback a).obj doublePoleCoefficient)
      ≃ₗ[Γ(T,⊤)] newtonCentreGlobalIdeal.map g.appTop.hom := by
  let : IsAffine S := by unfold S ambientNewtonSpace; infer_instance
  let : QuasiCompact witnessNewtonToAmbient := inferInstance
  have h : IsCompact (Set.univ : Set X) := by
    simpa using QuasiCompact.isCompact_preimage (f := witnessNewtonToAmbient)
      (Set.univ : Set S) isOpen_univ isCompact_univ
  let : CompactSpace X := ⟨h⟩
  let : Algebra R Γ(T,⊤) := g.appTop.hom.toAlgebra
  let : Module.Flat R Γ(T,⊤) := RingHom.flat_algebraMap_iff.mp g.flat_appTop
  let F := ModuleCat.extendScalars g.appTop.hom
  let Q := flatAffineModuleSectionsIso H doublePoleCoefficient
  let j := F.mapIso newtonDoublePoleGlobalIdealEquiv.toModuleIso
  exact (Q.symm ≪≫ j.symm).toLinearEquiv.trans
    (flatTensorIdealEquiv R Γ(T,⊤) newtonCentreGlobalIdeal)

#print axioms newtonDoublePoleGlobalIdealEquiv
#print axioms newtonDoublePoleFlatIdealEquiv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

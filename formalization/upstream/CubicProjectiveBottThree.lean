import MumfordUpstream.CubicProjectiveColumnBasis
import MumfordUpstream.CubicProjectiveGlobalEuler
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! # Acyclicity of the native sheaf `Ω³(3)` on complex projective four-space -/

namespace MumfordUpstream.CubicProjectiveBottThree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CubicProjectiveColumnBasis CubicProjectiveEuler CubicProjectiveEulerCharts
open CubicProjectiveEulerComparison CubicProjectiveGlobalContractions CubicProjectiveGlobalEuler
open CubicProjectiveKoszul CubicProjectiveTensorUnit CubicProjectiveVanishing
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

private abbrev positiveTwist := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence positiveBundle).functor
private abbrev twiceTwisted := positiveTwist ⋙ twist
private abbrev body := Line.Bundles.structureModule projectiveFourSpace

private def unitAfterTwists : twiceTwisted.obj body ≅ projectiveFourSpaceTwist (-1) :=
  twist.mapIso (tensorStructureUnitIso positiveBundle.sheaf) ≪≫ targetIso

private abbrev other (i : Fin 5) := Subtype.restrict (fun j => j ≠ i) eulerSummands

private def allButPivot (i : Fin 5) : (⨁ other i) ⟶ globalEulerTarget :=
  biproduct.fromSubtype eulerSummands (fun j => j ≠ i) ≫ globalEulerMiddleMap

set_option backward.isDefEq.respectTransparency false in
private theorem factor_column (j : Fin 5) :
    unitAfterTwists.inv ≫ twiceTwisted.map (globalContractionColumn j) = globalEulerColumn j := by
  let g := globalContractionColumn j
  let e := tensorStructureUnitIso positiveBundle.sheaf
  have hg : positiveTwist.map g = 𝟙 positiveBundle.sheaf ⊗ₘ g :=
    (id_tensorHom positiveBundle.sheaf g).symm
  change (targetIso.inv ≫ twist.map e.inv) ≫ twist.map (positiveTwist.map g) =
    targetIso.inv ≫ twist.map (e.inv ≫ (𝟙 positiveBundle.sheaf ⊗ₘ g))
  exact (Category.assoc _ _ _).trans (congrArg (targetIso.inv ≫ ·)
    ((congrArg (twist.map e.inv ≫ ·) (congrArg twist.map hg)).trans (twist.map_comp _ _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem allButPivot_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map (allButPivot i)) := by
  let f := (chart i).ι
  let F := Scheme.Modules.pullback f
  let G := globalContractionComplement i
  let S : ChartIndex i → projectiveFourSpace.Modules := fun _ => body
  let W : (⨁ other i) ≅ twiceTwisted.obj (∐ S) :=
    biproduct.isoCoproduct (other i) ≪≫
      Sigma.mapIso (fun _ : ChartIndex i => unitAfterTwists.symm) ≪≫
      asIso (sigmaComparison twiceTwisted S)
  have hW (j : ChartIndex i) :
      biproduct.ι (other i) j ≫ W.hom = unitAfterTwists.inv ≫ twiceTwisted.map (Sigma.ι S j) := by
    simp only [W, Iso.trans_hom, biproduct.isoCoproduct_hom, biproduct.ι_desc_assoc,
      Sigma.ι_mapIso_hom_assoc, Iso.symm_hom, asIso_hom]
    exact congrArg (unitAfterTwists.inv ≫ ·) (ι_comp_sigmaComparison twiceTwisted S j)
  have hFactor : allButPivot i = W.hom ≫ twiceTwisted.map G := by
    apply biproduct.hom_ext'
    intro j
    have hC := Sigma.ι_comp_desc (fun k : ChartIndex i => globalContractionColumn k.val) j
    have hcol : biproduct.ι (other i) j ≫ allButPivot i = globalEulerColumn j.val := by
      rw [allButPivot, biproduct.ι_fromSubtype_assoc, globalEulerMiddleMap, biproduct.ι_desc]
    calc
      _ = globalEulerColumn j.val := hcol
      _ = unitAfterTwists.inv ≫ twiceTwisted.map (globalContractionColumn j.val) := (factor_column j.val).symm
      _ = unitAfterTwists.inv ≫ twiceTwisted.map (Sigma.ι S j ≫ G) :=
        congrArg (fun q => unitAfterTwists.inv ≫ twiceTwisted.map q) hC.symm
      _ = _ := by rw [twiceTwisted.map_comp, ← Category.assoc, ← hW, Category.assoc]
  have hPul := globalContractionComplement_pullback_isIso i
  let : IsIso (F.map G) := hPul
  let T₁ := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence (positiveBundle.pullback f)).functor
  have hPos : IsIso ((positiveTwist ⋙ F).map G) :=
    (NatIso.isIso_map_iff (LineBundle.TensorPullbackFunctor.lineBundleTensorPullbackFunctorIso f positiveBundle) G).mpr
      (T₁.map_isIso (F.map G))
  let : IsIso (F.map (positiveTwist.map G)) := hPos
  let T₂ := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence (negTwoBundle.pullback f)).functor
  have hNeg : IsIso ((twist ⋙ F).map (positiveTwist.map G)) :=
    (NatIso.isIso_map_iff (LineBundle.TensorPullbackFunctor.lineBundleTensorPullbackFunctorIso f negTwoBundle)
      (positiveTwist.map G)).mpr (T₂.map_isIso (F.map (positiveTwist.map G)))
  let : IsIso (F.map (twiceTwisted.map G)) := hNeg
  change IsIso (F.map (allButPivot i))
  rw [hFactor, F.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem globalEulerComparison_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map globalEulerComparison) := by
  let F := Scheme.Modules.pullback (chart i).ι
  let S := F.obj ∘ eulerSummands
  let : F.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    exact Functor.additive_of_preservesBinaryBiproducts F
  let Q := F.mapBiproduct eulerSummands
  let Q' := F.mapBiproduct (other i)
  let f := F.map twistedEulerMap ≫ Q.hom
  let g := Q.inv ≫ F.map globalEulerMiddleMap
  have hPivot : f ≫ biproduct.π S i = F.map (eulerComponent i) := by
    have hQ : Q.hom ≫ biproduct.π S i = F.map (biproduct.π eulerSummands i) :=
      Functor.biproductComparison_π F eulerSummands i
    change (F.map twistedEulerMap ≫ Q.hom) ≫ _ = _
    rw [Category.assoc, hQ, ← F.map_comp, twistedEulerMap, biproduct.lift_π]
  let : IsIso (f ≫ biproduct.π S i) := hPivot.symm ▸ eulerComponent_pullback_isIso i
  have hfg : f ≫ g = 0 := by
    change (F.map twistedEulerMap ≫ Q.hom) ≫ Q.inv ≫ F.map globalEulerMiddleMap = _
    rw [Category.assoc, Q.hom_inv_id_assoc, ← F.map_comp, globalEulerMiddleMap_condition, F.map_zero]
  have hInc :
      biproduct.fromSubtype S (fun j => j ≠ i) ≫ Q.inv =
      Q'.inv ≫ F.map (biproduct.fromSubtype eulerSummands (fun j => j ≠ i)) := by
    apply biproduct.hom_ext'
    intro j
    simp only [Q, Q', Functor.mapBiproduct_inv, biproduct.ι_fromSubtype_assoc,
      biproduct.ι_desc, biproduct.ι_desc_assoc, ← F.map_comp, biproduct.ι_fromSubtype]
  have hOther : IsIso (biproduct.fromSubtype S (fun j => j ≠ i) ≫ g) := by
    have he : biproduct.fromSubtype S (fun j => j ≠ i) ≫ g = Q'.inv ≫ F.map (allButPivot i) := by
      change _ ≫ Q.inv ≫ _ = _
      rw [← Category.assoc,hInc, Category.assoc, ← F.map_comp]
      rfl
    let : IsIso (F.map (allButPivot i)) := allButPivot_pullback_isIso i
    rw [he]
    infer_instance
  let d := cokernel.desc f g hfg
  let : IsIso d := Mumford.CoordinateCokernel.cokernel_desc_isIso_of_otherSummands S f i g hfg hOther
  let J := PreservesCokernel.iso F twistedEulerMap ≪≫ (cokernelCompIsIso (F.map twistedEulerMap) Q.hom).symm
  have hJ : F.map (cokernel.π twistedEulerMap) ≫ J.hom = Q.hom ≫ cokernel.π f := by
    rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom, Iso.symm_hom, cokernelCompIsIso_inv,
      cokernel.π_desc]
  let D := cokernel.desc twistedEulerMap globalEulerMiddleMap globalEulerMiddleMap_condition
  have hD : F.map D = J.hom ≫ d := by
    apply (cancel_epi (F.map (cokernel.π twistedEulerMap))).mp
    rw [← F.map_comp, cokernel.π_desc, ← Category.assoc, hJ, Category.assoc]
    change F.map globalEulerMiddleMap = Q.hom ≫ cokernel.π f ≫ cokernel.desc f g hfg
    rw [cokernel.π_desc]
    exact (Q.hom_inv_id_assoc (F.map globalEulerMiddleMap)).symm
  change IsIso (F.map (D ≫ globalEulerTargetIso.hom))
  rw [F.map_comp, hD]
  infer_instance

theorem globalEulerComparison_isIso : IsIso globalEulerComparison := by
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
  intro x
  obtain ⟨i, hi⟩ := chartCover.exists_mem x
  exact ⟨chart i, hi, globalEulerComparison_pullback_isIso i⟩

/-- All Zariski cohomology groups of the actual algebraic sheaf `Ω³(3)`
on complex projective four-space vanish. -/
theorem nativeThreeFormsTwisted_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H nativeThreeFormsTwisted n) := by
  let : IsIso globalEulerComparison := globalEulerComparison_isIso
  let F := AffineH.Projective.zariskiFunctor projectiveFourSpace n
  let E := F.mapIso (asIso globalEulerComparison)
  let : Subsingleton (F.obj twistedEulerCokernel) := twistedEulerCokernel_acyclic n
  constructor
  intro x y
  exact (ConcreteCategory.bijective_of_isIso E.inv).1 (Subsingleton.elim (E.inv x) (E.inv y))

#print axioms globalEulerComparison_pullback_isIso
#print axioms globalEulerComparison_isIso
#print axioms nativeThreeFormsTwisted_acyclic

end

end MumfordUpstream.CubicProjectiveBottThree

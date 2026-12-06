import Mumford.SuccessorCoproduct
import Mumford.CoordinateCokernel
import MumfordUpstream.CubicProjectiveSimplePoleFrames
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! # Acyclicity of absolute fourth forms with a relative cubic twist -/

namespace MumfordUpstream.CubicProjectiveSimplePoleVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveSimplePoleSections CubicProjectiveSimplePoleMorphisms CubicProjectiveSimplePoleRelation
open CubicProjectiveSimplePoleFrames CubicRelativeEuler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable {R : Type} [CommRing R]

private abbrev X := relativeProjectiveFour R
private abbrev O := Line.Bundles.structureModule (relativeProjectiveFour R)
private abbrev N := relativeTwist R (-2)
private abbrev L := relativeTwist R (-1)
private abbrev S := relativeEulerSummands R
private abbrev E := relativeEulerCokernel R
private abbrev other (i : Fin 5) := Subtype.restrict (fun j => j ≠ i) (S (R := R))

private def complementQuotient (i : Fin 5) : (⨁ other (R := R) i) ⟶ E (R := R) :=
  biproduct.fromSubtype (S (R := R)) (fun j => j ≠ i) ≫ cokernel.π (relativeEulerMap R)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem complementQuotient_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (complementQuotient (R := R) i)) := by
  let F := Scheme.Modules.pullback (relativeChart R i).ι
  let B := F.obj ∘ S (R := R)
  let : F.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    exact Functor.additive_of_preservesBinaryBiproducts F
  let Q := F.mapBiproduct (S (R := R))
  let Q' := F.mapBiproduct (other (R := R) i)
  let f := F.map (relativeEulerMap R) ≫ Q.hom
  have hPivot : f ≫ biproduct.π B i = F.map (relativeEulerComponent R i) := by
    have hQ : Q.hom ≫ biproduct.π B i = F.map (biproduct.π (S (R := R)) i) :=
      Functor.biproductComparison_π F (S (R := R)) i
    change (F.map (relativeEulerMap R) ≫ Q.hom) ≫ _ = _
    rw [Category.assoc, hQ, ← F.map_comp, relativeEulerMap, biproduct.lift_π]
  let : IsIso (f ≫ biproduct.π B i) := hPivot.symm ▸ relativeEulerComponent_pullback_isIso R i
  let J := PreservesCokernel.iso F (relativeEulerMap R) ≪≫
    (cokernelCompIsIso (F.map (relativeEulerMap R)) Q.hom).symm
  have hJ : F.map (cokernel.π (relativeEulerMap R)) ≫ J.hom = Q.hom ≫ cokernel.π f := by
    rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom, Iso.symm_hom, cokernelCompIsIso_inv,
      cokernel.π_desc]
  let inc := biproduct.fromSubtype (S (R := R)) (fun j => j ≠ i)
  let inc' := biproduct.fromSubtype B (fun j => j ≠ i)
  have hIncInv : inc' ≫ Q.inv = Q'.inv ≫ F.map inc := by
    apply biproduct.hom_ext'
    intro j
    simp only [inc, inc', Q, Q', Functor.mapBiproduct_inv, biproduct.ι_fromSubtype_assoc,
      biproduct.ι_desc, biproduct.ι_desc_assoc, ← F.map_comp, biproduct.ι_fromSubtype]
  have hInc : F.map inc ≫ Q.hom = Q'.hom ≫ inc' := by
    apply (cancel_mono Q.inv).mp
    calc
      _ = F.map inc := (Category.assoc _ _ _).trans ((congrArg (F.map inc ≫ ·) Q.hom_inv_id).trans (Category.comp_id _))
      _ = Q'.hom ≫ Q'.inv ≫ F.map inc := (Q'.hom_inv_id_assoc (F.map inc)).symm
      _ = Q'.hom ≫ inc' ≫ Q.inv := congrArg (Q'.hom ≫ ·) hIncInv.symm
      _ = _ := (Category.assoc _ _ _).symm
  let D := Mumford.CoordinateCokernel.cokernelIsoOtherSummands B f i
  have he : F.map (complementQuotient (R := R) i) ≫ J.hom = Q'.hom ≫ D.inv := by
    change F.map (inc ≫ cokernel.π (relativeEulerMap R)) ≫ J.hom = Q'.hom ≫ inc' ≫ cokernel.π f
    rw [F.map_comp, Category.assoc, hJ, ← Category.assoc, hInc, Category.assoc]
  let : IsIso (F.map (complementQuotient (R := R) i) ≫ J.hom) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ J.hom

private def complementIndex (i : Fin 5) : Fin 4 ≃ {j : Fin 5 // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun _ _ h => i.succAbove_right_injective (congrArg Subtype.val h), fun j => by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨k, Subtype.ext hk⟩⟩

private def complementReindex (i : Fin 5) :
    (∐ fun _ : Fin 4 => L (R := R)) ≅ ⨁ other (R := R) i :=
  Sigma.reindex (complementIndex i) (other (R := R) i) ≪≫ (biproduct.isoCoproduct (other (R := R) i)).symm

private def fourEulerEntries (i : Fin 5) :
    (∐ fun _ : Fin 4 => N (R := R)) ⟶ (∐ fun _ : Fin 4 => L (R := R)) :=
  Sigma.desc (fun j : Fin 4 => relativeEulerComponent R i ≫ Sigma.ι (fun _ : Fin 4 => L (R := R)) j)

private def fourColumns (i : Fin 5) :
    (∐ fun _ : Fin 4 => N (R := R)) ⟶ E (R := R) :=
  fourEulerEntries (R := R) i ≫ (complementReindex (R := R) i).hom ≫ complementQuotient (R := R) i

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem ι_fourColumns (i : Fin 5) (j : Fin 4) :
    Sigma.ι (fun _ : Fin 4 => N (R := R)) j ≫ fourColumns (R := R) i =
      relativeEulerComponent R i ≫ biproduct.ι (S (R := R)) (i.succAbove j) ≫ cokernel.π (relativeEulerMap R) := by
  let A := fun _ : Fin 4 => L (R := R)
  let B := other (R := R) i
  let p := complementIndex i
  let J : (∐ A) ≅ (∐ B) := Sigma.reindex p B
  let c := (biproduct.isoCoproduct B).inv ≫ complementQuotient (R := R) i
  have hJ : Sigma.ι A j ≫ J.hom = Sigma.ι B (p j) := Sigma.ι_reindex_hom p B j
  have hReindex : Sigma.ι A j ≫ (complementReindex (R := R) i).hom ≫ complementQuotient (R := R) i =
      biproduct.ι (S (R := R)) (i.succAbove j) ≫ cokernel.π (relativeEulerMap R) := by
    change Sigma.ι A j ≫ (J.hom ≫ (biproduct.isoCoproduct B).inv) ≫ complementQuotient (R := R) i = _
    calc
      _ = (Sigma.ι A j ≫ J.hom) ≫ c := by simp only [c, Category.assoc]
      _ = Sigma.ι B (p j) ≫ c := congrArg (· ≫ c) hJ
      _ = _ := by
        simp only [c, biproduct.isoCoproduct_inv, Sigma.ι_comp_desc_assoc, complementQuotient]
        change biproduct.ι (Subtype.restrict (fun j => j ≠ i) (S (R := R))) (p j) ≫
          biproduct.fromSubtype (S (R := R)) (fun j => j ≠ i) ≫ cokernel.π (relativeEulerMap R) = _
        rw [biproduct.ι_fromSubtype_assoc]
        rfl
  simpa only [fourColumns, fourEulerEntries, Sigma.ι_comp_desc_assoc, Category.assoc] using
    congrArg (relativeEulerComponent R i ≫ ·) hReindex

set_option backward.isDefEq.respectTransparency false in
private theorem fourColumns_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (fourColumns (R := R) i)) := by
  let F := Scheme.Modules.pullback (relativeChart R i).ι
  let b : Fin 4 → (relativeProjectiveFour R).Modules := fun _ => N (R := R)
  let c : Fin 4 → (relativeProjectiveFour R).Modules := fun _ => L (R := R)
  let : IsIso (F.map (relativeEulerComponent R i)) := relativeEulerComponent_pullback_isIso R i
  let I := asIso (sigmaComparison F b)
  let J := asIso (sigmaComparison F c)
  let D := Sigma.mapIso (fun _ : Fin 4 => asIso (F.map (relativeEulerComponent R i)))
  have h : F.map (fourEulerEntries (R := R) i) = I.inv ≫ D.hom ≫ J.hom := by
    apply (cancel_epi I.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply Sigma.hom_ext
    intro j
    simp only [I, J, D, asIso_hom, ι_comp_sigmaComparison_assoc, Sigma.ι_mapIso_hom_assoc,
      ← F.map_comp, fourEulerEntries, Sigma.ι_comp_desc]
    rw [F.map_comp, ι_comp_sigmaComparison]
  let : IsIso (F.map (fourEulerEntries (R := R) i)) := h.symm ▸ inferInstance
  let : IsIso (F.map (complementQuotient (R := R) i)) := complementQuotient_pullback_isIso i
  change IsIso (F.map (fourColumns (R := R) i))
  rw [fourColumns, F.map_comp, F.map_comp]
  infer_instance

private abbrev sourceFamily : Fin 5 → (relativeProjectiveFour R).Modules := fun _ => O (R := R)
private abbrev negFamily : Fin 5 → (relativeProjectiveFour R).Modules := fun _ => N (R := R)

private def sourceSplit :
    (relativeNegativeTwist R).obj (∐ sourceFamily (R := R)) ≅
      N (R := R) ⊞ (∐ fun _ : Fin 4 => N (R := R)) :=
  (asIso (sigmaComparison (relativeNegativeTwist R) (sourceFamily (R := R)))).symm ≪≫
    Sigma.mapIso (fun _ : Fin 5 => relativeEulerSourceIso R) ≪≫
    Mumford.SuccessorCoproduct.splitFirst (negFamily (R := R))

private def sourceComparison (i : Fin 5) :
    (relativeNegativeTwist R).obj (∐ sourceFamily (R := R)) ⟶ N (R := R) ⊞ E (R := R) :=
  (sourceSplit (R := R)).hom ≫ biprod.map (𝟙 (N (R := R))) (fourColumns (R := R) i)

set_option backward.isDefEq.respectTransparency false in
private theorem sourceComparison_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (sourceComparison (R := R) i)) := by
  let F := Scheme.Modules.pullback (relativeChart R i).ι
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let a := F.mapBiprod (N (R := R)) (∐ fun _ : Fin 4 => N (R := R))
  let b := F.mapBiprod (N (R := R)) (E (R := R))
  let : IsIso (F.map (fourColumns (R := R) i)) := fourColumns_pullback_isIso i
  let D := biprod.mapIso (Iso.refl (F.obj (N (R := R)))) (asIso (F.map (fourColumns (R := R) i)))
  let g := biprod.map (𝟙 (N (R := R))) (fourColumns (R := R) i)
  have h : F.map g = a.hom ≫ D.hom ≫ b.inv := by
    apply (cancel_epi a.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · simp only [a, b, D, g, Functor.mapBiprod_inv, biprod.inl_desc_assoc, biprod.mapIso_hom,
        Iso.refl_hom, asIso_hom, biprod.inl_map_assoc, Category.id_comp, ← F.map_comp]
      rw [biprod.inl_map, Category.id_comp, biprod.inl_desc]
    · simp only [a, b, D, g, Functor.mapBiprod_inv, biprod.inr_desc_assoc, biprod.mapIso_hom,
        Iso.refl_hom, asIso_hom, biprod.inr_map_assoc, ← F.map_comp]
      rw [biprod.inr_map, biprod.inr_desc, F.map_comp]
  let : IsIso (F.map g) := h.symm ▸ inferInstance
  change IsIso (F.map ((sourceSplit (R := R)).hom ≫ g))
  rw [F.map_comp]
  infer_instance

variable [Algebra ℂ R]

set_option backward.isDefEq.respectTransparency false in
private theorem sourceComparison_factors (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    sourceComparison (R := R) i ≫ comparisonToNestedTarget F =
      (relativeNegativeTwist R).map (frameComparison F i) := by
  let T := relativeNegativeTwist R
  let P := sourceFamily (R := R)
  let J := asIso (sigmaComparison T P)
  let a := sourceSplit (R := R)
  let b := biprod.map (𝟙 (N (R := R))) (fourColumns (R := R) i)
  let c := comparisonToNestedTarget F
  apply (cancel_epi J.hom).mp
  apply Sigma.hom_ext
  intro j
  let q := Sigma.ι (fun k : Fin 5 => T.obj (P k)) j
  have hs : q ≫ J.hom ≫ a.hom =
      (relativeEulerSourceIso R).hom ≫ Sigma.ι (negFamily (R := R)) j ≫
        (Mumford.SuccessorCoproduct.splitFirst (negFamily (R := R))).hom := by
    simp only [a, q, P, T, sourceSplit, Iso.trans_hom, Iso.symm_hom, J, asIso_hom, asIso_inv,
      IsIso.hom_inv_id_assoc, Sigma.ι_mapIso_hom_assoc]
  have hf : q ≫ J.hom ≫ T.map (frameComparison F i) =
      T.map (frameColumn F i j) := by
    simp only [q, P, J, asIso_hom, ι_comp_sigmaComparison_assoc, ← T.map_comp, frameComparison, Sigma.ι_comp_desc]
  have hc (k : Fin 5) :
      ((relativeEulerSourceIso R).hom ≫ Sigma.ι (negFamily (R := R)) k ≫
        (Mumford.SuccessorCoproduct.splitFirst (negFamily (R := R))).hom) ≫ b ≫ c =
          T.map (frameColumn F i k) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [b, c, Category.assoc, Mumford.SuccessorCoproduct.ι_zero_splitFirst_assoc, biprod.inl_map_assoc,
        Category.id_comp, comparisonToNestedTarget, biprod.inl_desc, frameColumn, Fin.cases_zero, verticalComparison,
        Iso.hom_inv_id_assoc, T]
    · simp only [b, c, Category.assoc, Mumford.SuccessorCoproduct.ι_succ_splitFirst_assoc, biprod.inr_map_assoc,
        comparisonToNestedTarget, biprod.inr_desc, frameColumn, Fin.cases_succ]
      change (relativeEulerSourceIso R).hom ≫ Sigma.ι (fun _ : Fin 4 => N (R := R)) l ≫ fourColumns (R := R) i ≫
        cokernel.desc (relativeEulerMap R) (horizontalMiddleComparison F) (horizontalMiddleComparison_comp F) = _
      rw [ι_fourColumns_assoc, cokernel.π_desc, horizontalMiddleComparison, biproduct.ι_desc]
      let e := relativeEulerSourceIso R
      let D := relativeEulerTargetIso R
      let s : O (R := R) ⟶ (positiveBundle R).sheaf := coordinateSection R i
      let z := nestedHorizontal F (i.succAbove l)
      change e.hom ≫ (e.inv ≫ T.map s ≫ D.hom) ≫ D.inv ≫ T.map z = T.map (s ≫ z)
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← T.map_comp]
  change q ≫ J.hom ≫ (a.hom ≫ b) ≫ c = q ≫ J.hom ≫ T.map (frameComparison F i)
  calc
    _ = (q ≫ J.hom ≫ a.hom) ≫ b ≫ c := by simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ b ≫ c) hs).trans ((hc j).trans hf.symm)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSimplePoleComparison_pullback_isIso (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (relativeChart R i).ι).map (relativeSimplePoleComparison F)) := by
  let f := (relativeChart R i).ι
  let G := Scheme.Modules.pullback f
  let T := relativeNegativeTwist R
  let m := frameComparison F i
  let : IsIso (G.map m) := frameComparison_pullback_isIso F i
  let T' := (LineBundle.TensorEquivalence.lineBundleTensorEquivalence ((relativeNegativeBundle R).pullback f)).functor
  have hT : IsIso (G.map (T.map m)) :=
    (NatIso.isIso_map_iff (LineBundle.TensorPullbackFunctor.lineBundleTensorPullbackFunctorIso f (relativeNegativeBundle R))
      m).mpr (T'.map_isIso (G.map m))
  let : IsIso (G.map (sourceComparison (R := R) i)) := sourceComparison_pullback_isIso i
  have h : IsIso (G.map (sourceComparison (R := R) i) ≫ G.map (comparisonToNestedTarget F)) := by
    rw [← G.map_comp, sourceComparison_factors]
    exact hT
  let : IsIso (G.map (sourceComparison (R := R) i) ≫ G.map (comparisonToNestedTarget F)) := h
  let : IsIso (G.map (comparisonToNestedTarget F)) := IsIso.of_isIso_comp_left (G.map (sourceComparison (R := R) i)) _
  change IsIso (G.map (comparisonToNestedTarget F ≫ (simplePoleTargetIso R).hom))
  rw [G.map_comp]
  infer_instance

theorem relativeSimplePoleComparison_isIso (F : AbsoluteCoordinateFrames R) :
    IsIso (relativeSimplePoleComparison F) := by
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
  intro x
  obtain ⟨i, hi⟩ := (relativeChartCover R).exists_mem x
  exact ⟨relativeChart R i, hi, relativeSimplePoleComparison_pullback_isIso F i⟩

/-- The actual algebraic absolute fourth-form sheaf with a cubic twist has
vanishing Zariski cohomology on any of the permitted affine base models. -/
theorem absoluteFourFormsCubicTwist_acyclic (F : AbsoluteCoordinateFrames R) (n : ℕ) :
    Subsingleton (AffineH.Projective.H (twistedAbsoluteForms R 3) n) := by
  let G := AffineH.Projective.zariskiFunctor (relativeProjectiveFour R) n
  let B := N (R := R) ⊞ E (R := R)
  let : IsIso (relativeSimplePoleComparison F) := relativeSimplePoleComparison_isIso F
  let e := G.mapIso (asIso (relativeSimplePoleComparison F))
  have hN : IsZero (G.obj (N (R := R))) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr (relativeTwist_acyclic R (-2) (by decide) (by decide) n)
  have hE : IsZero (G.obj (E (R := R))) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr (relativeEulerCokernel_acyclic R n)
  have hB : IsZero (G.obj B) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← G.map_id, ← biprod.total, G.map_add, G.map_comp, G.map_comp]
    rw [hN.eq_of_tgt (G.map biprod.fst) 0, hE.eq_of_tgt (G.map biprod.snd) 0, zero_comp, zero_comp, add_zero]
  let : Subsingleton (G.obj B) := AddCommGrpCat.isZero_iff_subsingleton.mp hB
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso e.inv).1 (Subsingleton.elim _ _)⟩

#print axioms relativeSimplePoleComparison_isIso
#print axioms absoluteFourFormsCubicTwist_acyclic

end

end MumfordUpstream.CubicProjectiveSimplePoleVanishing

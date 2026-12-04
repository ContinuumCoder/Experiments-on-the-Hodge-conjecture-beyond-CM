import MumfordUpstream.AlgebraicFirstFiltrationPullback
import MumfordUpstream.DerivedBrutalFirstTruncation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSectionModules

/-! Degree-zero terms and global constants in the native algebraic
de Rham complex. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open MumfordUpstream.DerivedFirstFiltrationInjection

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (X : Over ProjectiveSpace.complexBase)

private abbrev R (U : X.left.Opensᵒᵖ) := (Algebraic.Sheaves.sectionAlgebraFunctor X).obj U
private abbrev L := Algebraic.Sheaves.algebraicDeRhamSheafComplex X
private abbrev P := Algebraic.Sheaves.formPresheaf X 0
private abbrev A := Algebraic.Sheaves.constantComplexSheaf X
private abbrev J := Opens.grothendieckTopology X.left

private def regularFunctions : X.left.Opensᵒᵖ ⥤ ModuleCat ℂ :=
  Algebraic.Sheaves.sectionAlgebraFunctor X ⋙ AlgebraSectionModules.commAlgToModules ℂ

private def zeroFormPresheafIso : regularFunctions X ≅ P X :=
  NatIso.ofComponents (fun U =>
    (Algebraic.Forms.zeroFormsEquiv (R X U)).symm.toModuleIso) (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change Algebraic.Forms.zeroSymbol (R X V) (((Algebraic.Sheaves.sectionAlgebraFunctor X).map i) a) =
        Algebraic.Forms.pullback ((Algebraic.Sheaves.sectionAlgebraFunctor X).map i).hom 0
          (Algebraic.Forms.zeroSymbol (R X U) a)
      let a₀ : R X U := a
      exact (Algebraic.Forms.pullback_symbol ((Algebraic.Sheaves.sectionAlgebraFunctor X).map i).hom
        (fun _ : Fin 1 => a₀)).symm)

private theorem regularFunctions_isSheaf : Presheaf.IsSheaf (J X) (regularFunctions X) := by
  apply Presheaf.isSheaf_of_isSheaf_comp (J X) (regularFunctions X) (forget (ModuleCat ℂ))
  let e : regularFunctions X ⋙ forget (ModuleCat ℂ) ≅ X.left.presheaf ⋙ forget CommRingCat :=
    NatIso.ofComponents (fun U => by
      change (Γ(X.left,U.unop) : Type) ≅ (Γ(X.left,U.unop) : Type)
      exact Iso.refl _) (by intro U V i; rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).mpr
    (Presheaf.isSheaf_comp_of_isSheaf (J X) X.left.presheaf (forget CommRingCat) X.left.sheaf.property)

private def rawZeroSection (U : X.left.Opensᵒᵖ) : (P X).obj U ⟶ ((L X).X 0).obj.obj U :=
  (toSheafify (J X) (P X)).app U

private theorem rawZeroSection_isIso (U : X.left.Opensᵒᵖ) : IsIso (rawZeroSection X U) := by
  let : IsIso (toSheafify (J X) (P X)) := isIso_toSheafify (J X)
    ((Presheaf.isSheaf_of_iso_iff (zeroFormPresheafIso X)).mp (regularFunctions_isSheaf X))
  exact ((asIso (toSheafify (J X) (P X))).app U).isIso_hom

private theorem differential_zeroSymbol_one {B : Type} [CommRing B] [Algebra ℂ B] :
    Algebraic.Forms.differential B 0 (Algebraic.Forms.zeroSymbol B 1) = 0 := by
  let b : Fin 2 → B := Fin.cons (1 : B) (fun _ : Fin 1 => 1)
  change Algebraic.Forms.differential B 0 (Algebraic.Forms.formSymbol B (fun _ => 1)) = 0
  rw [Algebraic.Forms.differential_symbol]
  have hb : Function.update b (Fin.succ 0) (algebraMap ℂ B 1) = b := by
    funext i
    fin_cases i <;> simp [b,Fin.cons]
  have h := Algebraic.Forms.FormRelation.constant (A := B) 1 b 0 1
  rw [hb] at h
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h)

private theorem zeroSection_one_closed :
    ((L X).d 0 1).hom.app (op ⊤)
      (rawZeroSection X (op ⊤) (Algebraic.Forms.zeroSymbol (R X (op ⊤)) 1)) = 0 := by
  let u := toSheafify (J X) (P X)
  let v := toSheafify (J X) (Algebraic.Sheaves.formPresheaf X 1)
  let d := Algebraic.Sheaves.presheafDifferential X 0
  have h := (sheafificationAdjunction (J X) (ModuleCat ℂ)).unit.naturality d
  have h' := ConcreteCategory.congr_hom
    (congrArg (fun f => f.app (op (⊤ : X.left.Opens))) h.symm)
    (Algebraic.Forms.zeroSymbol (R X (op ⊤)) 1)
  change ((L X).d 0 1).hom.app (op ⊤)
    (u.app (op ⊤) (Algebraic.Forms.zeroSymbol (R X (op ⊤)) 1)) =
    v.app (op ⊤) (Algebraic.Forms.differential (R X (op ⊤)) 0
      (Algebraic.Forms.zeroSymbol (R X (op ⊤)) 1)) at h'
  exact h'.trans (by rw [differential_zeroSymbol_one,map_zero])

/-- On a variety with only constant global regular functions, the
original section differential in degree zero vanishes. -/
theorem algebraicGlobalDegreeZeroDifferential_eq_zero
    (h : Function.Surjective (algebraMap ℂ (R X (op ⊤)))) :
    ((L X).d 0 1).hom.app (op ⊤) = 0 := by
  let B := R X (op ⊤)
  let s := Algebraic.Forms.zeroSymbol B
  let T := rawZeroSection X (op ⊤)
  let : IsIso T := rawZeroSection_isIso X (op ⊤)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso T).surjective x
  obtain ⟨z,rfl⟩ := (Algebraic.Forms.zeroFormsEquiv B).symm.surjective y
  obtain ⟨c,rfl⟩ := h z
  let d := (((L X).d 0 1).hom.app (op ⊤)).hom
  let r : B →ₗ[ℂ] _ := (d.comp T.hom).comp s
  change r (algebraMap ℂ B c) = 0
  have ha : algebraMap ℂ B c = c • (1 : B) := by simp [Algebra.smul_def]
  have hr : r 1 = 0 := zeroSection_one_closed X
  rw [ha,map_smul,hr,smul_zero]

/-- The first algebraic filtration in degree one injects on a smooth
projective curve with constant global functions. -/
theorem algebraicTruncationClass_one_injective_of_constants
    (h : Function.Surjective (algebraMap ℂ (R X (op ⊤)))) :
    Function.Injective (algebraicTruncationClass X 1 1) := by
  let L₀ := L X
  have hA (v : A X ⟶ L₀.X 0) : v ≫ L₀.d 0 1 = 0 := by
    let e := ConstantSheafSections.constantHomSectionsLinearEquiv (L₀.X 1)
    apply e.injective
    rw [map_zero,ConstantSheafSections.constantHomSectionsLinearEquiv_naturality,
      algebraicGlobalDegreeZeroDifferential_eq_zero X h]
    rfl
  have hI := firstTruncationClass_injective_of_degreeZeroClosed L₀ (A X) hA
  let e := Analytic.De.algebraicSheafIntExtensionIso X
  let S := shiftFunctor (DerivedCategory (Algebraic.Sheaves.ComplexSheaves X)) (1 : ℤ)
  let Q := DerivedCategory.Q (C := Algebraic.Sheaves.ComplexSheaves X)
  let j := HomologicalComplex.extendMap
    (OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD.HodgeFiltration.inclusion L₀ 1)
    (ComplexShape.embeddingUpIntGE 0)
  intro u v huv
  change u ≫ S.map (Q.map (j ≫ e.inv)) = v ≫ S.map (Q.map (j ≫ e.inv)) at huv
  apply hI
  change u ≫ S.map (Q.map j) = v ≫ S.map (Q.map j)
  apply (cancel_mono (S.map (Q.map e.inv))).mp
  simpa only [Functor.map_comp,Category.assoc] using huv

#print axioms algebraicGlobalDegreeZeroDifferential_eq_zero
#print axioms algebraicTruncationClass_one_injective_of_constants

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

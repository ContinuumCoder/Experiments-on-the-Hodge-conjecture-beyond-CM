import MumfordUpstream.DerivedResolutionSectionClass
import MumfordUpstream.NonnegativeSectionCocycle
import MumfordUpstream.SingularDerivedResolutionReadout
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionMapExtension
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! Evaluating the derived singular cocycle on the global unit gives
the ordinary singular cochain class. -/

namespace MumfordUpstream.SingularResolutionGlobalSections

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
open HomologicalComplex Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open Derived.DerivedSheafBetti
open CochainClasses.Homology ConstantSheafSections
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000

variable {T : TopCat.{0}} [StronglyLocallyContractibleSpace T] [MetrizableSpace T]

private abbrev C := ModuleCat.{0} ℂ
private abbrev S := ComplexSheaves T
private abbrev A := standardConstantSheaf T
private abbrev I := SingularInjective.singularInjectiveResolution T
private abbrev L := (I (T := T)).cocomplex
private abbrev G := FlasqueBiproduct.sections (⊤ : Opens T)
private abbrev Γ := Sheaf.Γ (Opens.grothendieckTopology T) C
private abbrev n₀ (n : ℕ) := (n : ℤ)
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev K := nonnegativeCochainPlus (L (T := T))
private abbrev P := (G (T := T)).mapHomologicalComplex (.up ℕ)
private abbrev W := (P (T := T)).obj (L (T := T))

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : (Γ (T := T)).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) C).right_adjoint_additive
local instance : (G (T := T)).Additive :=
  (constantSheafAdj (Opens.grothendieckTopology T) C
    (isTerminalTop : IsTerminal (⊤ : Opens T))).right_adjoint_additive
local instance singularResolutionSectionsPreservesZero : (G (T := T)).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor C (n₀ n)

private def ΓTopIso : Γ (T := T) ≅ G (T := T) :=
  Sheaf.ΓNatIsoSheafSections _ _ (isTerminalTop : IsTerminal (⊤ : Opens T))

private def ΓCochainTopIso :
    ((Γ (T := T)).mapCochainComplexPlus.obj K).obj ≅ (W (T := T)).extend E := by
  let G₀ := G (T := T)
  letI : G₀.PreservesZeroMorphisms := singularResolutionSectionsPreservesZero
  let a : Γ (T := T) ≅ G₀ := ΓTopIso
  exact (NatIso.mapHomologicalComplex a (.up ℤ)).app (L.extend E) ≪≫
    Complex.Extension.mapExtendIso G₀ E (L (T := T))

private theorem ΓTopExtendedCocycle (n : ℕ) (z : A (T := T) ⟶ (L (T := T)).X n) :
    Γ.map (ExtendedAcyclicCocycles.Ext.extendedCocycle A L n z) ≫
      (ΓCochainTopIso (T := T)).hom.f (n₀ n) ≫
      ((W (T := T)).extendXIso E (show E.f n = n₀ n by simp [E,n₀])).hom =
    Γ.map z ≫ ΓTopIso.hom.app (L.X n) := by
  let p := ((L (T := T)).extendXIso E (show E.f n = n₀ n by simp [E,n₀]))
  let s := ((W (T := T)).extendXIso E (show E.f n = n₀ n by simp [E,n₀]))
  let d := Complex.Extension.mapExtendIso (G (T := T)) E (L (T := T))
  let I₀ := (ΓTopIso (T := T)).hom
  have h₁ := ResolutionMapExtension.Complex.mapExtendIso_hom_f (G (T := T)) E (L (T := T))
    (i := n) (i' := n₀ n)
    (show E.f n = n₀ n by simp [E,n₀])
  change d.hom.f (n₀ n) ≫ s.hom = G.map p.hom at h₁
  change Γ.map (z ≫ p.inv) ≫ (I₀.app _ ≫ d.hom.f (n₀ n)) ≫ s.hom = _
  simp only [Category.assoc,h₁]
  rw [← I₀.naturality p.hom,Γ.map_comp]
  simp only [Category.assoc,← Γ.map_comp_assoc,p.inv_hom_id,Γ.map_id,Category.id_comp]
  rfl

private def ΓResolvedKernelReadout (n : ℕ) :
    (H n).obj ((DerivedCategory.Plus.Q (C := C)).obj ((Γ (T := T)).mapCochainComplexPlus.obj K)) ≅
      (W (T := T)).homology n :=
  (DerivedCategory.homologyFunctorFactors C (n₀ n)).app ((Γ (T := T)).mapCochainComplexPlus.obj K).obj ≪≫
    (homologyFunctor C (.up ℤ) (n₀ n)).mapIso (ΓCochainTopIso (T := T)) ≪≫
    (W (T := T)).extendHomologyIso E (by simp [E,n₀])

private theorem ΓResolutionUnit_isIso : IsIso ((Γ (T := T)).rightDerivedFunctorPlusUnit.app K) := by
  let : ∀ i, Injective ((K (T := T)).obj.X i) := fun i => by
    change Injective (((L (T := T)).extend E).X i)
    infer_instance
  exact isIso_rightDerivedUnit_of_injective Γ K

/-- Read the standard injective model in the original nonnegative
global sections. -/
abbrev singularInjectiveTopReadout (n : ℕ) := ΓResolvedKernelReadout (T := T) n

/-- The section-level isomorphism in the standard global readout. -/
abbrev singularInjectiveTopCochainIso := ΓCochainTopIso (T := T)

/-- The standard global unit reads the original ordinary cocycle in
the singular injective resolution. -/
theorem evaluateSingularResolutionCocycle (n : ℕ) (z : A (T := T) ⟶ (L (T := T)).X n)
    (hz : z ≫ L.d n (n+1) = 0) :
    let u := (constantSheafΓAdj (Opens.grothendieckTopology T) C).unit.app (ModuleCat.of ℂ ℂ)
    let d := @asIso _ _ _ _ ((Γ (T := T)).rightDerivedFunctorPlusUnit.app K) ΓResolutionUnit_isIso
    let j := ExtendedAcyclicCocycles.Ext.extendedCocycle A L n z
    let hj := ExtendedAcyclicCocycles.Ext.extendedCocycle_closed A L n z hz
    (derivedConstantSectionClass Γ K (n₀ n) (cochainConstantSectionClass (singleCocyclePlus j hj)) ≫
      (H n).map d.inv ≫ (ΓResolvedKernelReadout (T := T) n).hom) (u (1 : ℂ)) =
      cochainClass (W (T := T)) n (constantHomSectionsEquiv (L.X n) z)
        (by
          have h := constantHomSectionsLinearEquiv_naturality z (L.d n (n+1))
          rw [hz,map_zero] at h
          exact h.symm) := by
  dsimp only
  rw [derivedConstantSectionClass_single_cocycle]
  let Q := DerivedCategory.Plus.Q (C := C)
  let X := (Γ (T := T)).mapCochainComplexPlus.obj K
  let a := (constantSheafΓAdj (Opens.grothendieckTopology T) C).unit.app (ModuleCat.of ℂ ℂ) (1 : ℂ)
  let d := @asIso _ _ _ _ ((Γ (T := T)).rightDerivedFunctorPlusUnit.app (K (T := T)))
    (ΓResolutionUnit_isIso (T := T))
  let f := (ΓCochainTopIso (T := T)).hom
  let z₀ := Γ.map (ExtendedAcyclicCocycles.Ext.extendedCocycle A L n z)
  have hz₀ : z₀ ≫ X.obj.d (n₀ n) (n₀ n+1) = 0 := by
    have hj := ExtendedAcyclicCocycles.Ext.extendedCocycle_closed A L n z hz
    change Γ.map _ ≫ Γ.map ((L.extend E).d (n₀ n) (n₀ n+1)) = 0
    exact (Γ.map_comp _ _).symm.trans ((congrArg Γ.map hj).trans (Γ.map_zero _ _))
  let h := (DerivedCategory.homologyFunctorFactors C (n₀ n)).app X.obj
  have hIso : (H n).map d.hom ≫ (H n).map d.inv = 𝟙 _ := (H n).mapIso d |>.hom_inv_id
  have hRead : (ΓResolvedKernelReadout (T := T) n).hom =
      h.hom ≫ homologyMap f (n₀ n) ≫ (W.extendHomologyIso E (show E.f n = n₀ n by simp [E,n₀])).hom := rfl
  change ((X.obj.liftCycles z₀ (n₀ n+1) (by simp) hz₀ ≫ X.obj.homologyπ (n₀ n) ≫
    h.inv ≫ (H n).map d.hom) ≫ (H n).map d.inv ≫ (ΓResolvedKernelReadout n).hom) a = _
  simp only [Category.assoc,hRead,reassoc_of% hIso,h.inv_hom_id_assoc]
  rw [reassoc_of% (liftCycles_homologyMap f (n₀ n) z₀ hz₀)]
  rw [cochainClass_of_extendedSection]
  have he : ((z₀ ≫ f.f (n₀ n)) ≫ (W.extendXIso E (show E.f n = n₀ n by simp [E,n₀])).hom) a =
      constantHomSectionsEquiv (L.X n) z := by
    rw [Category.assoc,ΓTopExtendedCocycle]
    let a₀ := constantSheafΓAdj (Opens.grothendieckTopology T) C
    let a₁ := constantSheafAdj (Opens.grothendieckTopology T) C (isTerminalTop : IsTerminal (⊤ : Opens T))
    have h₀ := Adjunction.unit_rightAdjointUniq_hom_app a₀ a₁ (ModuleCat.of ℂ ℂ)
    have h₁ := ΓTopIso.hom.naturality z
    change Γ.map z ≫ ΓTopIso.hom.app _ = ΓTopIso.hom.app _ ≫ G.map z at h₁
    rw [h₁]
    change a₀.unit.app _ ≫ ΓTopIso.hom.app (A (T := T)) = a₁.unit.app _ at h₀
    change ((a₀.unit.app _ ≫ ΓTopIso.hom.app _ ≫ G.map z) (1 : ℂ)) = _
    rw [← Category.assoc,h₀,constantHomSectionsEquiv_apply,Adjunction.homEquiv_unit]
    rfl
  let W₀ := W (T := T)
  have hcompare {x y : W₀.X n} (h : x = y)
      (hx : W₀.d n (n+1) x = 0) (hy : W₀.d n (n+1) y = 0) :
      cochainClass W₀ n x hx = cochainClass W₀ n y hy := by
    subst y
    rfl
  apply hcompare
  exact he

private abbrev e := OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn T

def standardConstantToSingularResolution (T : TopCat.{0})
    [StronglyLocallyContractibleSpace T] [MetrizableSpace T] :
    singleZero (A (T := T)) ⟶ K (T := T) :=
  ⟨(CochainComplex.singleFunctor (S (T := T)) 0).map (e (T := T)).hom ≫
    (injectiveResolutionAugmentationPlus (I (T := T))).hom⟩

private theorem standardConstantToSingularResolution_full :
    (DerivedCategory.Q (C := S (T := T))).map (standardConstantToSingularResolution T).hom =
      (DerivedCategory.singleFunctor (S (T := T)) 0).map (e (T := T)).hom ≫
        (DerivedCategory.Q (C := S (T := T))).map (injectiveResolutionAugmentationPlus (I (T := T))).hom := by
  change (DerivedCategory.Q (C := S (T := T))).map (_ ≫ _) = _
  rw [Functor.map_comp]
  rfl

/-- Ordinary Betti cohomology is the hypercohomology of the standard
constant sheaf, via the same cocycle as the library's derived comparison. -/
def singularGlobalComparison (n : ℕ) :
    (H n).obj ((Γ (T := T)).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (singleZero (A (T := T))))) ≅
      OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n := by
  let a := standardConstantToSingularResolution T
  have ha : QuasiIso a.hom := by
    change QuasiIso ((CochainComplex.singleFunctor _ 0).map (e (T := T)).hom ≫
      (injectiveResolutionAugmentationPlus (I (T := T))).hom)
    change QuasiIso ((CochainComplex.singleFunctor _ 0).map (e (T := T)).hom ≫
      AugmentationExtension.Complex.extendAugmentation (I (T := T)).ι)
    infer_instance
  let : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) a ha
  exact (H n).mapIso ((Γ (T := T)).rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map a)) ≪≫
    (@asIso _ _ _ _ ((Γ (T := T)).rightDerivedFunctorPlusUnit.app (K (T := T)))
      (ΓResolutionUnit_isIso (T := T))).symm) ≪≫
    ΓResolvedKernelReadout (T := T) n ≪≫ (SingularInjective.singularInjectiveSectionsCohomologyIso T n).symm

theorem standardConstantToSingularResolution_isIso :
    IsIso (DerivedCategory.Plus.Q.map (standardConstantToSingularResolution T)) := by
  let a := standardConstantToSingularResolution T
  let J := DerivedCategory.Plus.Q (C := S (T := T))
  have ha : QuasiIso a.hom := by
    change QuasiIso ((CochainComplex.singleFunctor _ 0).map (e (T := T)).hom ≫
      AugmentationExtension.Complex.extendAugmentation (I (T := T)).ι)
    infer_instance
  exact Localization.inverts J (CochainComplex.Plus.quasiIso _) a ha

theorem singularGlobalComparison_inv_readout (n : ℕ) :
    let q := DerivedCategory.Plus.Q.map (standardConstantToSingularResolution T)
    letI : IsIso q := standardConstantToSingularResolution_isIso (T := T)
    (singularGlobalComparison (T := T) n).inv =
      (SingularInjective.singularInjectiveSectionsCohomologyIso T n).hom ≫
        (singularInjectiveTopReadout (T := T) n).inv ≫
        (H n).map ((Γ (T := T)).rightDerivedFunctorPlusUnit.app K) ≫
        (H n).map ((Γ (T := T)).rightDerivedFunctorPlus.map (inv q)) := by
  intro q
  simp only [singularGlobalComparison,Iso.trans_inv,Functor.mapIso_inv,Iso.symm_inv,asIso_inv,
    Functor.map_comp,Category.assoc]
  rfl

#print axioms singularGlobalComparison_inv_readout

theorem singularGlobalComparison_readout (n : ℕ)
    (b : OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n) :
    let a := (constantSheafΓAdj (Opens.grothendieckTopology T) C).unit.app (ModuleCat.of ℂ ℂ) (1 : ℂ)
    (singularGlobalComparison (T := T) n).hom
      (derivedConstantSectionClass (Γ (T := T)) (singleZero (A (T := T))) (n : ℤ)
        (singularDerivedConstantLinearEquiv T n b) a) = b := by
  dsimp only
  obtain ⟨z,hz,hI,hC⟩ := SingularDerivedResolutionReadout.exists_singularDerived_resolutionCocycle T n b
  apply (SingularInjective.singularInjectiveSectionsCohomologyIso T n).toLinearEquiv.injective
  let a := (constantSheafΓAdj (Opens.grothendieckTopology T) C).unit.app (ModuleCat.of ℂ ℂ) (1 : ℂ)
  let p := standardConstantToSingularResolution T
  let d := @asIso _ _ _ _ ((Γ (T := T)).rightDerivedFunctorPlusUnit.app (K (T := T)))
    (ΓResolutionUnit_isIso (T := T))
  let h := (H n).map ((Γ (T := T)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map p))
  let v := (H n).map d.inv ≫ (ΓResolvedKernelReadout (T := T) n).hom
  let f : (DerivedCategory.singleFunctor (S (T := T)) 0).obj (A (T := T)) ⟶
      (DerivedCategory.Q.obj (singleZero (A (T := T))).obj)⟦(n : ℤ)⟧ :=
    singularDerivedConstantLinearEquiv T n b
  simp only [singularGlobalComparison,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,
    Iso.symm_hom,asIso_hom]
  change (SingularInjective.singularInjectiveSectionsCohomologyIso T n).hom
    (((h ≫ v) ≫ (SingularInjective.singularInjectiveSectionsCohomologyIso T n).inv)
      (derivedConstantSectionClass Γ (singleZero (A (T := T))) (n : ℤ) f a)) = _
  let e₀ := SingularInjective.singularInjectiveSectionsCohomologyIso T n
  change (e₀.inv ≫ e₀.hom) ((h ≫ v)
    (derivedConstantSectionClass Γ (singleZero (A (T := T))) (n : ℤ) f a)) = _
  rw [e₀.inv_hom_id]
  change (derivedConstantSectionClass Γ (singleZero (A (T := T))) (n : ℤ) f ≫ h ≫ v) a =
    (SingularInjective.singularInjectiveSectionsCohomologyIso T n).hom b
  have hNat := derivedConstantSectionClass_natural (Γ (T := T)) p (n : ℤ) f
  rw [← reassoc_of% hNat]
  have hRead : f ≫ (DerivedCategory.Q.map p.hom)⟦(n : ℤ)⟧' =
      cochainConstantSectionClass (singleCocyclePlus
        (ExtendedAcyclicCocycles.Ext.extendedCocycle A L n z)
        (ExtendedAcyclicCocycles.Ext.extendedCocycle_closed A L n z hz)) := by
    rw [standardConstantToSingularResolution_full,Functor.map_comp,← Category.assoc,hI]
    exact injectiveResolutionExtClass_post_augmentation (C := S (T := T)) (X := A (T := T))
      (I (T := T)) n z hz
  rw [hRead]
  exact (evaluateSingularResolutionCocycle n z hz).trans hC.symm

#print axioms evaluateSingularResolutionCocycle
#print axioms singularGlobalComparison_readout

end
end MumfordUpstream.SingularResolutionGlobalSections

import MumfordUpstream.AdditiveHolomorphicBettiReadout
import MumfordUpstream.AbsoluteFromNativeStandardTarget
import MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
import MumfordUpstream.AdditiveHolomorphicConstantCochain
import MumfordUpstream.ExtendedCoefficientAugmentation
import MumfordUpstream.PositiveCochainDerivedDirectImage

/-! The ordinary holomorphic comparison and the additive absolute
comparison normalize the same degree-zero constant coefficients. -/

namespace MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.AbsoluteFromNativeStandardTarget MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open MumfordUpstream.ExtendedCoefficientAugmentation MumfordUpstream.IntegerResolutionAugmentation
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.SingularResolutionGlobalSections
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev S (T : TopCat.{0}) := T.Sheaf C
private abbrev A (T : TopCat.{0}) := T.Sheaf Ab
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) C
private abbrev Γ₀ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) Ab
private abbrev G := complexSheafUnderlying
private abbrev e := ComplexShape.embeddingUpIntGE 0
private abbrev Z := ComplexShape.up ℤ
private abbrev N := ComplexShape.up ℕ

local instance (T : TopCat.{0}) : HasDerivedCategory (S T) := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : HasDerivedCategory (A T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) C).right_adjoint_additive
local instance (T : TopCat.{0}) : (Γ₀ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) Ab).right_adjoint_additive

private abbrev Q (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := A T)
private abbrev Qc (T : TopCat.{0}) := DerivedCategory.Plus.Q (C := S T)
private abbrev R (T : TopCat.{0}) (n : ℕ) :=
  (Γ₀ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
private abbrev Rc (T : TopCat.{0}) (n : ℕ) :=
  (Γ T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C (n : ℤ)
private abbrev std (T : TopCat.{0}) := DeRhamResolution.constantComplexSheafOn T
private abbrev std₀ (T : TopCat.{0}) := complexSupportConstant T
private abbrev coef (T : TopCat.{0}) := additiveStandardComplexConstantIso T
private abbrev st (T : TopCat.{0}) := singleZero (std T)
private abbrev cs (T : TopCat.{0}) := singleZero ((G T).obj (std T))
private abbrev ca (T : TopCat.{0}) := positiveComplex ((CochainComplex.single₀ (A T)).obj (std₀ T))

private abbrev singleMapPlus (T : TopCat.{0}) : (G T).mapCochainComplexPlus.obj (st T) ≅ cs T :=
  (CochainComplex.Plus.fullyFaithfulι (A T)).preimageIso
    ((singleMapHomologicalComplex (G T) Z 0).app (std T))

/-- The literal positive additive constants in ordinary localization,
identified with the underlying linear degree-zero sheaf. -/
def absoluteStandardAdditiveCoefficients (T : TopCat.{0}) : ca T ≅ cs T :=
  (CochainComplex.Plus.fullyFaithfulι (A T)).preimageIso
    (extendSingleIso e (std₀ T) 0 0 rfl ≪≫
      (CochainComplex.singleFunctor (A T) 0).mapIso (coef T))

private theorem extendCoefficientAugmentation_at {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {L : C} {K : CochainComplex C ℕ} (f : (single C N 0).obj L ⟶ K)
    (d : N.Embedding Z) (hd : d = ComplexShape.embeddingUpNat) (h₀ : d.f 0 = 0) :
    (singleMapHomologicalComplex G Z 0).inv.app L ≫
      (G.mapHomologicalComplex Z).map ((extendSingleIso d L 0 0 h₀).inv ≫ extendMap f d) ≫
      (mapExtendCanonicalIso G K d).hom =
    (extendSingleIso d (G.obj L) 0 0 h₀).inv ≫
      extendMap ((singleMapHomologicalComplex G N 0).inv.app L ≫ (G.mapHomologicalComplex N).map f) d := by
  subst d
  exact extendCoefficientAugmentation G f

private theorem extend_single_inv_natural_at {C : Type*} [Category C] [Abelian C]
    {L M : C} (f : L ⟶ M) (d : N.Embedding Z)
    (hd : d = ComplexShape.embeddingUpNat) (h₀ : d.f 0 = 0) :
    (single C Z 0).map f ≫ (extendSingleIso d M 0 0 h₀).inv =
      (extendSingleIso d L 0 0 h₀).inv ≫ extendMap ((single C N 0).map f) d := by
  subst d
  exact extend_single_inv_natural f

variable (T : TopCat.{0}) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private abbrev K := Holomorphic.SheafComplex.sheafComplex F T
private abbrev P := (G T).mapHomologicalComplex N
private abbrev L := holomorphicPlus T F
private abbrev L₀ := additiveHolomorphicPlus T F
private abbrev N₀ := positiveComplex ((P T).obj (K T F))

/-- Forgetting complex coefficients and extending the native holomorphic
complex to integer degrees commute. -/
def holomorphicUnderlyingPositiveIso : L₀ T F ≅ N₀ T F :=
  (CochainComplex.Plus.fullyFaithfulι (A T)).preimageIso (mapExtendCanonicalIso (G T) (K T F) e)

private abbrev a := standardHolomorphicAugmentationPlus T F
private abbrev a₀ := additiveHolomorphicConstantAugmentation (E := F) (M := T)

/-- The augmentation of the additive holomorphic complex is the
underlying standard augmentation in the two positive-cochain models. -/
theorem holomorphicUnderlyingPositive_augmentation :
    (absoluteStandardAdditiveCoefficients T).hom ≫ (singleMapPlus T).inv ≫
      (G T).mapCochainComplexPlus.map (a T F) ≫ (holomorphicUnderlyingPositiveIso T F).hom =
    positiveComplexMap (a₀ T F) := by
  apply (CochainComplex.Plus.ι (A T)).map_injective
  let J := (CochainComplex.singleFunctor (A T) 0)
  let u := (coef T).hom
  let i := (extendSingleIso e (std₀ T) 0 0 rfl).hom
  let v := (extendSingleIso e ((G T).obj (std T)) 0 0 rfl).inv
  let b := holomorphicConstantAugmentation F T
  let c := (singleMapHomologicalComplex (G T) N 0).inv.app (std T) ≫ (P T).map b
  let m := (singleMapHomologicalComplex (G T) Z 0).inv.app (std T)
  let z := ((G T).mapHomologicalComplex Z).map ((extendSingleIso e (std T) 0 0 rfl).inv ≫ extendMap b e)
  let k := (mapExtendCanonicalIso (G T) (K T F) e).hom
  change (i ≫ J.map u) ≫ m ≫ z ≫ k = extendMap (a₀ T F) e
  have hc : m ≫ z ≫ k = v ≫ extendMap c e :=
    extendCoefficientAugmentation_at (G T) b e embeddingUpIntGE_zero_eq_nat rfl
  have hu : J.map u ≫ v = (extendSingleIso e (std₀ T) 0 0 rfl).inv ≫
      extendMap ((CochainComplex.single₀ (A T)).map u) e :=
    extend_single_inv_natural_at u e embeddingUpIntGE_zero_eq_nat rfl
  have ha : a₀ T F = (CochainComplex.single₀ (A T)).map u ≫ c := Category.assoc _ _ _
  rw [Category.assoc, hc,← Category.assoc (J.map u),hu]
  let j := (extendSingleIso e (std₀ T) 0 0 rfl)
  let w := (CochainComplex.single₀ (A T)).map u
  change (j.hom ≫ j.inv ≫ extendMap w e) ≫ extendMap c e = extendMap (a₀ T F) e
  rw [j.hom_inv_id_assoc, ← extendMap_comp]
  exact congrArg (extendMap · e) ha.symm

variable [FiniteDimensional ℝ F] [MetrizableSpace T]
  [StronglyLocallyContractibleSpace T] [LocallyPathConnectedSpace T]

/-- The additive standard constants on the complement read into its
ordinary singular Betti cohomology with the absolute normalization. -/
def absoluteStandardComplexBettiIso (n : ℕ) :
    (R T n).obj ((Q T).obj (ca T)) ≅ UC.obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n) :=
  (R T n).mapIso ((Q T).mapIso (absoluteStandardAdditiveCoefficients T)) ≪≫
    (complexAbsoluteStandardFromNative T n).symm

private theorem inverse_square {C : Type*} [Category C]
    {A B A' B' : C} (s : A ≅ A') (t : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B')
    (h : f ≫ t.hom = s.hom ≫ g) : g ≫ t.inv = s.inv ≫ f := by
  apply (cancel_epi s.hom).mp
  rw [← Category.assoc,← h,Category.assoc,t.hom_inv_id,Category.comp_id,s.hom_inv_id_assoc]

private theorem remove_terminal_iso {C : Type*} [Category C] {A B D : C}
    (e : B ≅ D) (f : A ⟶ B) (g : A ⟶ D) (h : f ≫ e.hom = g) :
    g ≫ e.inv = f := by
  rw [← h,Category.assoc,e.hom_inv_id,Category.comp_id]

/-- The comparison through the holomorphic augmentation is the
standard absolute comparison already on the actual cochains. -/
theorem additiveHolomorphicConstantAugmentation_Betti (n : ℕ) :
    (R T n).map ((Q T).map (positiveComplexMap (a₀ T F))) ≫
      (R T n).map ((Q T).map (holomorphicUnderlyingPositiveIso T F).inv) ≫
      (additiveHolomorphicBettiIso T F n).hom = (absoluteStandardComplexBettiIso T n).hom := by
  let φ := R T n
  let q := Q T
  let γ := q ⋙ φ
  let uh := complexUnderlyingHypercohomologyIso T (L T F) (n : ℤ)
  let us := complexUnderlyingHypercohomologyIso T (st T) (n : ℤ)
  let f := a T F
  let b := (G T).mapCochainComplexPlus.map f
  let c := absoluteStandardAdditiveCoefficients T
  let x := singleMapPlus T
  let y := holomorphicUnderlyingPositiveIso T F
  let B := holomorphicBettiIso T F n
  let s := singularGlobalComparison (T := T) n
  let d := (Rc T n).map ((Qc T).map f)
  have hn : UC.map d ≫ uh.hom = us.hom ≫ φ.map (q.map b) :=
    complexUnderlyingHypercohomologyIso_natural T f (n : ℤ)
  have hd : φ.map (q.map b) ≫ uh.inv = us.inv ≫ UC.map d :=
    inverse_square us uh (UC.map d) (φ.map (q.map b)) hn
  have hB : UC.map d ≫ UC.map B.hom = UC.map s.hom :=
    (UC.map_comp d B.hom).symm.trans (congrArg UC.map (standardHolomorphicAugmentationPlus_Betti T F n))
  have ha := holomorphicUnderlyingPositive_augmentation T F
  let u := positiveComplexMap (a₀ T F)
  have h₀ : (c.hom ≫ x.inv ≫ b) ≫ y.hom = u :=
    (Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) (Category.assoc _ _ _)).trans ha)
  have h₁ : γ.map u ≫ γ.map y.inv = γ.map c.hom ≫ γ.map x.inv ≫ γ.map b := by
    calc
      _ = γ.map (u ≫ y.inv) := (γ.map_comp _ _).symm
      _ = γ.map (c.hom ≫ x.inv ≫ b) := congrArg γ.map (remove_terminal_iso y _ _ h₀)
      _ = _ := (γ.map_comp _ _).trans (congrArg (γ.map c.hom ≫ ·) (γ.map_comp _ _))
  change γ.map u ≫ γ.map y.inv ≫ uh.inv ≫ UC.map B.hom =
    γ.map c.hom ≫ γ.map x.inv ≫ us.inv ≫ UC.map s.hom
  rw [← Category.assoc (γ.map u),h₁]
  simp only [Category.assoc]
  exact congrArg (fun z => γ.map c.hom ≫ γ.map x.inv ≫ z)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ UC.map B.hom) hd).trans ((Category.assoc _ _ _).trans (congrArg (us.inv ≫ ·) hB))))

#print axioms holomorphicUnderlyingPositive_augmentation
#print axioms additiveHolomorphicConstantAugmentation_Betti

end
end MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

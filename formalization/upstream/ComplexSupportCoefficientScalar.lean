import MumfordUpstream.ComplexSingularCoefficientScalar

/-! The ordinary supported injective cohomology identifies the complex
scalar transferred from the coefficients with the native scalar. -/

namespace MumfordUpstream.ComplexSingularSupportDerived

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexCochainScalar
open MumfordUpstream.ComplexSingularSupportForget
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev E := ComplexShape.embeddingUpNat
private abbrev F (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev K (X : TopCat.{0}) := SheafResolution.singularSheafComplex X
private abbrev S (X : TopCat.{0}) (U : Opens X) :=
  supportedSingularSheafComplex (ModuleCat.of ℂ ℂ) X U
private abbrev Y (X : TopCat.{0}) := complexSingularAbsoluteComplex X
private abbrev I (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X, ⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev b (X : TopCat.{0}) : complexSingularConstantComplex X ⟶ I X := ⟨constantAugmentation X⟩
private abbrev s (X : TopCat.{0}) (a : ℂ) : Y X ⟶ Y X :=
  ⟨extendMap (complexSingularNatScalar X a) E⟩
private abbrev t (X : TopCat.{0}) (a : ℂ) : I X ⟶ I X := ⟨complexInjectiveScalar X a⟩
private abbrev c (X : TopCat.{0}) (a : ℂ) : complexSingularConstantComplex X ⟶ complexSingularConstantComplex X :=
  ⟨extendMap (complexStandardConstantScalar X a) E⟩

local instance supportCoeffScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance supportCoeffScalarAdditive (X : TopCat.{0}) (U : Opens X) : (F X U).Additive where
  map_add {G H} u v := by
    let j : (F X U).obj H ⟶ H := kernel.ι ((toOpenRestrictionPushforward X U).app H)
    let : Mono j := inferInstanceAs (Mono (kernel.ι ((toOpenRestrictionPushforward X U).app H)))
    apply (cancel_mono j).mp
    rw [Preadditive.add_comp]
    simp [F,j,sheafSectionsSupportedOutside,Preadditive.comp_add] <;> rfl

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R (X : TopCat.{0}) (U : Opens X) := (F X U).rightDerivedFunctorPlus
private abbrev P (X : TopCat.{0}) (U : Opens X) := (F X U).mapCochainComplexPlus

theorem complexSingularSupportDerivedIso_scalar (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U : Opens X) (a : ℂ) :
    (Q X).map ((P X U).map (s X a)) ≫ (complexSingularSupportDerivedIso X U).hom =
      (complexSingularSupportDerivedIso X U).hom ≫
        (Q X).map (relativeSupportComplexScalar X U a) := by
  apply complexSingularSupportDerivedIso_natural X U (c X a) (s X a) (t X a)
  ·
    apply (CochainComplex.Plus.ι (A X)).map_injective
    change extendMap (complexSingularAugmentationNat X) E ≫ extendMap (complexSingularNatScalar X a) E =
      extendMap (complexStandardConstantScalar X a) E ≫ extendMap (complexSingularAugmentationNat X) E
    rw [← extendMap_comp,← extendMap_comp,complexSingularAugmentationNat_scalar]
  · exact (CochainComplex.Plus.ι (A X)).map_injective (constantAugmentation_complexInjectiveScalar X a)

#print axioms complexSingularSupportDerivedIso_scalar

private abbrev E₀ (X : TopCat.{0}) := (sheafForget X).mapHomologicalComplex (.up ℕ)
private abbrev m (X : TopCat.{0}) (U : Opens X) (a : ℂ) :=
  complexSheafComplexScalar X (S X U) a

private theorem supportedForgetCochainIso_scalar (X : TopCat.{0}) (U : Opens X) (a : ℂ) :
    (E₀ X).map (m X U a) ≫ (supportedForgetCochainIso U (K X)).hom =
      (supportedForgetCochainIso U (K X)).hom ≫
        ((F X U).mapHomologicalComplex (.up ℕ)).map (complexSingularNatScalar X a) := by
  let G := (F X U).mapHomologicalComplex (.up ℕ)
  let l := (E₀ X).obj (K X)
  let f := supportedForgetCochainIso U (K X)
  let u := ((sheafSectionsSupportedOutsideInclusion X U).mapHomologicalComplex (.up ℕ)).app l
  let v := (E₀ X).map (supportedSheafComplexInclusion U (K X))
  have hu : Mono u := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    change Mono ((sheafSectionsSupportedOutsideInclusion X U).app (l.X n))
    infer_instance
  have h₁ : f.hom ≫ u = v := supportedForgetCochainIso_inclusion U (K X)
  have h₂ : G.map (complexSingularNatScalar X a) ≫ u = u ≫ complexSingularNatScalar X a :=
    ((sheafSectionsSupportedOutsideInclusion X U).mapHomologicalComplex (.up ℕ)).naturality _
  have h₃ : m X U a ≫ supportedSheafComplexInclusion U (K X) =
      supportedSheafComplexInclusion U (K X) ≫ complexSheafComplexScalar X (K X) a := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (complexSheafScalar_naturality ((supportedSheafComplexInclusion U (K X)).f n) a).symm
  apply (cancel_mono u).mp
  rw [Category.assoc,Category.assoc,h₁,h₂,← Category.assoc,h₁]
  exact ((E₀ X).map_comp _ _).symm.trans
    ((congrArg (E₀ X).map h₃).trans ((E₀ X).map_comp _ _))

private theorem extendIntoSupport_scalar (X : TopCat.{0}) (U : Opens X) (a : ℂ) :
    let f := (E.extendFunctor (A X)).mapIso (supportedForgetCochainIso U (K X)) ≪≫
      (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (F X U)
        (complexSingularAbsoluteNatComplex X) E).symm
    extendMap ((E₀ X).map (m X U a)) E ≫ f.hom =
      f.hom ≫ ((P X U).map (s X a)).hom := by
  intro f
  let j := (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (F X U)
    (complexSingularAbsoluteNatComplex X) E)
  let g := supportedForgetCochainIso U (K X)
  let k := complexSingularNatScalar X a
  have hn : ((P X U).map (s X a)).hom ≫ j.hom =
    j.hom ≫ extendMap (((F X U).mapHomologicalComplex (.up ℕ)).map k) E :=
    mapExtendCanonicalIso_naturality (F X U) (complexSingularAbsoluteNatComplex X) E k
  apply (cancel_mono j.hom).mp
  change (extendMap ((E₀ X).map (m X U a)) E ≫ (extendMap g.hom E ≫ j.inv)) ≫ j.hom =
    ((extendMap g.hom E ≫ j.inv) ≫ ((P X U).map (s X a)).hom) ≫ j.hom
  simp only [Category.assoc,j.inv_hom_id,hn,j.inv_hom_id_assoc,Category.comp_id]
  exact (extendMap_comp _ _ E).symm.trans
    ((congrArg (fun v => extendMap v E) (supportedForgetCochainIso_scalar X U a)).trans
      (extendMap_comp _ _ E))

#print axioms extendIntoSupport_scalar

private theorem composeIntertwining {B : Type*} [Category B] {M N P : B}
    (s : M ⟶ M) (t : N ⟶ N) (u : P ⟶ P) (f : M ⟶ N) (g : N ⟶ P)
    (hf : s ≫ f = f ≫ t) (hg : t ≫ g = g ≫ u) :
    s ≫ (f ≫ g) = (f ≫ g) ≫ u := by
  rw [← Category.assoc s,hf,Category.assoc,hg,Category.assoc]

/-- On the complex module of local relative cohomology the supported
endomorphism acts by the coefficient scalar. -/
theorem complexSingularSupportedCohomologyIso_scalar (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U : Opens X) (n : ℕ) (a : ℂ) :
    (sheafForget X).map (complexSheafScalar X ((S X U).homology n) a) ≫
      (complexSingularSupportedCohomologyIso X U n).hom =
    (complexSingularSupportedCohomologyIso X U n).hom ≫
      homologyMap (relativeSupportComplexScalar X U a).hom (n : ℤ) := by
  let U₀ := sheafForget X
  let L := S X U
  let K' := (E₀ X).obj L
  let us := (E₀ X).map (m X U a)
  let y := (P X U).obj (Y X)
  let z := relativeSupportComplex X U
  let φ := (P X U).map (s X a)
  let ψ := relativeSupportComplexScalar X U a
  let q := Q X
  let H := DerivedCategory.Plus.homologyFunctor (A X) (n : ℤ)
  let H' := homologyFunctor (A X) (.up ℤ) (n : ℤ)
  let h := DerivedCategory.homologyFunctorFactors (A X) (n : ℤ)
  let ed := (E.extendFunctor (A X)).mapIso (supportedForgetCochainIso U (K X)) ≪≫
    (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (F X U)
      (complexSingularAbsoluteNatComplex X) E).symm
  let e₀ := (L.sc n).mapHomologyIso U₀
  let e₁ := K'.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let e₂ := H'.mapIso ed
  let e₃ := h.app y.obj
  let e₄ := H.mapIso (complexSingularSupportDerivedIso X U)
  let e₅ := h.app z.obj
  let a₀ := U₀.map (complexSheafScalar X (L.homology n) a)
  let a₁ := homologyMap us n
  let a₂ := homologyMap (extendMap us E) (n : ℤ)
  let a₃ := homologyMap φ.hom (n : ℤ)
  let a₄ := H.map (q.map φ)
  let a₅ := H.map (q.map ψ)
  let a₆ := homologyMap ψ.hom (n : ℤ)
  have h₀ : a₀ ≫ e₀.inv = e₀.inv ≫ a₁ := by
    have hh := ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor _ _ n).map (m X U a)) U₀
    change U₀.map (homologyMap (m X U a) n) ≫ e₀.inv = e₀.inv ≫ a₁ at hh
    rw [complexSheafComplexScalar_homology] at hh
    exact hh
  have h₁ : a₁ ≫ e₁.inv = e₁.inv ≫ a₂ := by
    apply (cancel_mono e₁.hom).mp
    have hh := extendHomologyIso_hom_naturality us E (j := n) (j' := (n : ℤ)) rfl
    change a₂ ≫ e₁.hom = e₁.hom ≫ a₁ at hh
    rw [Category.assoc,Category.assoc,hh,e₁.inv_hom_id_assoc,e₁.inv_hom_id,Category.comp_id]
  have h₂ : a₂ ≫ e₂.hom = e₂.hom ≫ a₃ :=
    (H'.map_comp _ _).symm.trans
      ((congrArg H'.map (extendIntoSupport_scalar X U a)).trans (H'.map_comp _ _))
  have h₃ : a₃ ≫ e₃.inv = e₃.inv ≫ a₄ := h.inv.naturality φ.hom
  have h₄ : a₄ ≫ e₄.hom = e₄.hom ≫ a₅ :=
    (H.map_comp _ _).symm.trans
      ((congrArg H.map (complexSingularSupportDerivedIso_scalar X U a)).trans (H.map_comp _ _))
  have h₅ : a₅ ≫ e₅.hom = e₅.hom ≫ a₆ := h.hom.naturality ψ.hom
  have hr : a₀ ≫ (e₀.inv ≫ e₁.inv ≫ e₂.hom ≫ e₃.inv ≫ e₄.hom ≫ e₅.hom) =
      (e₀.inv ≫ e₁.inv ≫ e₂.hom ≫ e₃.inv ≫ e₄.hom ≫ e₅.hom) ≫ a₆ :=
    composeIntertwining _ _ _ _ _ h₀
      (composeIntertwining _ _ _ _ _ h₁
        (composeIntertwining _ _ _ _ _ h₂
          (composeIntertwining _ _ _ _ _ h₃ (composeIntertwining _ _ _ _ _ h₄ h₅))))
  change a₀ ≫ (e₀.symm ≪≫ e₁.symm ≪≫ e₂ ≪≫ e₃.symm ≪≫ e₄ ≪≫ e₅).hom =
    (e₀.symm ≪≫ e₁.symm ≪≫ e₂ ≪≫ e₃.symm ≪≫ e₄ ≪≫ e₅).hom ≫ a₆
  simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc] using hr

#print axioms complexSingularSupportedCohomologyIso_scalar

end
end MumfordUpstream.ComplexSingularSupportDerived

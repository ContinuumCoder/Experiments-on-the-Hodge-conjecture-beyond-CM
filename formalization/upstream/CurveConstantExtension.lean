import MumfordUpstream.ConstantModuleAcyclic
import Mumford.CurveCompactImage

/-!
# Extending locally constant functions across curve punctures

The ordinary coefficient sheaf extends across a puncture when punctured
connected neighborhoods remain nonempty and connected. The degree-zero
derived comparison then gives the native criterion for the compact
first-cohomology image.
-/

namespace Mumford.CurveConstantExtension

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.ConstantModuleAcyclic
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev lc (X : TopCat.{0}) := coefficientLocallyConstantSheaf Q X

private def preimageToOpen {U X : TopCat.{0}} (j : U ⟶ X) (V : Opens X) :
    C((Opens.map j).obj V, V) :=
  ⟨fun x => ⟨j x.val, x.property⟩, (j.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def lcRestriction {U X : TopCat.{0}} (j : U ⟶ X) :
    lc X ⟶ (rationalSheafPushforward j).obj (lc U) where
  hom :=
    { app := fun V => ModuleCat.ofHom {
        toFun := LocallyConstant.comap (preimageToOpen j V.unop)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      naturality := by
        intro W V r
        apply ConcreteCategory.hom_ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl }

/-- Around each point, there are arbitrarily small preconnected
neighborhoods whose inverse images are nonempty and preconnected. -/
def HasConnectedPreimageBasis {U X : TopCat.{0}} (j : U ⟶ X) : Prop :=
  ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧
    PreconnectedSpace W ∧ PreconnectedSpace ((Opens.map j).obj W) ∧ Nonempty ((Opens.map j).obj W)

private theorem lcRestriction_isIso {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : HasConnectedPreimageBasis j) : IsIso (lcRestriction j) := by
  let i := lcRestriction j
  have hi : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) i.hom := by
    constructor
    intro V a b hab x hx
    obtain ⟨W, hxW, hWV, hW, _, ⟨z⟩⟩ := hj x V.unop hx
    refine ⟨W, homOfLE hWV, ?_, hxW⟩
    change LocallyConstant.comap (Opens.toTopCat X |>.map (homOfLE hWV)).hom a =
      LocallyConstant.comap (Opens.toTopCat X |>.map (homOfLE hWV)).hom b
    let aW : LocallyConstant W ℚ := LocallyConstant.comap (Opens.toTopCat X |>.map (homOfLE hWV)).hom a
    let bW : LocallyConstant W ℚ := LocallyConstant.comap (Opens.toTopCat X |>.map (homOfLE hWV)).hom b
    let zW := preimageToOpen j W z
    change aW = bW
    have hval : aW zW = bW zW :=
      congrArg (fun c : LocallyConstant ((Opens.map j).obj V.unop) ℚ => c ⟨z.val, hWV z.property⟩) hab
    exact (aW.eq_const zW).trans (hval ▸ (bW.eq_const zW).symm)
  have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) i.hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff i.hom).2
    intro V a x hx
    obtain ⟨W, hxW, hWV, _, hW, ⟨z⟩⟩ := hj x V hx
    let A : LocallyConstant ((Opens.map j).obj W) ℚ := LocallyConstant.comap
      (Opens.toTopCat U |>.map ((Opens.map j).map (homOfLE hWV))).hom a
    refine ⟨W, hWV, ⟨LocallyConstant.const W (A z), ?_⟩, hxW⟩
    change LocallyConstant.const ((Opens.map j).obj W) (A z) = A
    exact (A.eq_const z).symm
  exact (Sheaf.isLocallyBijective_iff_isIso i).mp ⟨hi, hs⟩

private abbrev adj (X : TopCat.{0}) := constantSheafΓAdj (Opens.grothendieckTopology X) Coeff

private abbrev unit (X : TopCat.{0}) := (adj X).unit.app Q

private abbrev top (X : TopCat.{0}) := rationalGlobalSections_topIso X

private theorem unit_top (X : TopCat.{0}) :
    unit X ≫ (top X).hom.app (constantRationalSheaf X) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj Q)).app (op ⊤) := by
  have h := Adjunction.unit_rightAdjointUniq_hom_app (adj X)
    (constantSheafAdj (Opens.grothendieckTopology X) Coeff (isTerminalTop : IsTerminal (⊤ : Opens X))) Q
  exact h.trans (Category.id_comp _)

private def evaluatedUnit (X : TopCat.{0}) :
    Q ⟶ ModuleCat.of ℚ (LocallyConstant (⊤ : Opens X) ℚ) :=
  unit X ≫ (rationalGlobalSections X).map (constantModuleIso X Q).hom ≫ (top X).hom.app (lc X)

private theorem evaluatedUnit_eq (X : TopCat.{0}) :
    evaluatedUnit X =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj Q)).app (op ⊤) ≫ (constantModuleIso X Q).hom.hom.app (op ⊤) := by
  let A := (constantModuleIso X Q).hom
  let α := (rationalGlobalSections X).map A
  let b := (top X).hom.app (lc X)
  let p := (top X).hom.app (constantModule X Q)
  let g := A.hom.app (op (⊤ : Opens X))
  let η := (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    ((Functor.const (Opens X)ᵒᵖ).obj Q)).app (op (⊤ : Opens X))
  have hu : unit X ≫ p = η := unit_top X
  have hn : α ≫ b = p ≫ g := (top X).hom.naturality A
  change unit X ≫ α ≫ b = η ≫ g
  calc
    _ = unit X ≫ p ≫ g := congrArg (unit X ≫ ·) hn
    _ = (unit X ≫ p) ≫ g := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ g) hu

private theorem evaluatedUnit_apply (X : TopCat.{0}) (a : ℚ) :
    (evaluatedUnit X).hom a = LocallyConstant.const (⊤ : Opens X) a := by
  let V : Opens X := ⊤
  let η : Q ⟶ (constantModule X Q).obj.obj (op V) :=
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj Q)).app (op V)
  let g : (constantModule X Q).obj.obj (op V) ⟶ ModuleCat.of ℚ (LocallyConstant V ℚ) :=
    (constantModuleIso X Q).hom.hom.app (op V)
  have he : evaluatedUnit X = η ≫ g := evaluatedUnit_eq X
  have hn : g.hom (η.hom a) = LocallyConstant.const V a := constantModuleIso_hom_toSheafify X Q V a
  change (evaluatedUnit X).hom a = LocallyConstant.const V a
  rw [he]
  exact hn

private theorem pushforward_top {U X : TopCat.{0}} (j : U ⟶ X) (G : RationalSheaves U) :
    (rationalGlobalSections_pushforwardIso j).inv.app G ≫ (top X).hom.app ((rationalSheafPushforward j).obj G) =
      (top U).hom.app G := by
  let ρ := (top U).app G
  let σ := (top X).app ((rationalSheafPushforward j).obj G)
  change (ρ.hom ≫ 𝟙 _ ≫ σ.inv) ≫ σ.hom = ρ.hom
  simp only [Category.id_comp, Category.assoc, σ.inv_hom_id]
  exact Category.comp_id _

theorem constantSheafRestriction_compare {U X : TopCat.{0}} (j : U ⟶ X) :
    constantSheafRestriction j ≫ (rationalSheafPushforward j).map (constantModuleIso U Q).hom =
      (constantModuleIso X Q).hom ≫ lcRestriction j := by
  let F := rationalSheafPushforward j
  let A := (constantModuleIso U Q).hom
  let B := (constantModuleIso X Q).hom
  let badj := adj X
  let Γ := rationalGlobalSections X
  let v := constantSheafRestriction j
  let G := F.obj (lc U)
  let z := (top X).hom.app G
  let e := (rationalGlobalSections_pushforwardIso j).inv
  have hv : unit X ≫ Γ.map v = unit U ≫ e.app (constantRationalSheaf U) := by
    exact (Adjunction.homEquiv_unit badj _ _ v).symm.trans (Equiv.apply_symm_apply _ _)
  have he : e.app (constantRationalSheaf U) ≫ Γ.map (F.map A) =
      (rationalGlobalSections U).map A ≫ e.app (lc U) := (e.naturality A).symm
  apply (badj.homEquiv Q G).injective
  refine (Adjunction.homEquiv_unit badj _ _ _).trans (Eq.trans ?_ (Adjunction.homEquiv_unit badj _ _ _).symm)
  change unit X ≫ Γ.map (v ≫ F.map A) = unit X ≫ Γ.map (B ≫ lcRestriction j)
  apply (cancel_mono z).1
  have hLeft : (unit X ≫ Γ.map (v ≫ F.map A)) ≫ z =
      unit U ≫ (rationalGlobalSections U).map A ≫ (top U).hom.app (lc U) := by
    calc
      _ = (unit X ≫ Γ.map v) ≫ Γ.map (F.map A) ≫ z := by rw [Γ.map_comp]; simp only [Category.assoc]
      _ = (unit U ≫ e.app (constantRationalSheaf U)) ≫ Γ.map (F.map A) ≫ z := by rw [hv]
      _ = unit U ≫ (e.app (constantRationalSheaf U) ≫ Γ.map (F.map A)) ≫ z := by simp only [Category.assoc]
      _ = unit U ≫ (rationalGlobalSections U).map A ≫ e.app (lc U) ≫ z := by rw [he]; simp only [Category.assoc]
      _ = _ := congrArg (unit U ≫ (rationalGlobalSections U).map A ≫ ·) (pushforward_top j (lc U))
  let E := (sheafSections (Opens.grothendieckTopology X) Coeff).obj (op (⊤ : Opens X))
  have htop : Γ.map (lcRestriction j) ≫ z = (top X).hom.app (lc X) ≫ E.map (lcRestriction j) :=
    (top X).hom.naturality (lcRestriction j)
  have hRight : (unit X ≫ Γ.map (B ≫ lcRestriction j)) ≫ z =
      (unit X ≫ Γ.map B ≫ (top X).hom.app (lc X)) ≫ E.map (lcRestriction j) := by
    calc
      _ = unit X ≫ Γ.map B ≫ (Γ.map (lcRestriction j) ≫ z) := by
        rw [Γ.map_comp]
        simp only [Category.assoc]
      _ = _ := by rw [htop]; simp only [Category.assoc]
  rw [hLeft, hRight]
  apply ConcreteCategory.hom_ext
  intro a
  change evaluatedUnit U a = E.map (lcRestriction j) (evaluatedUnit X a)
  calc
    _ = LocallyConstant.const (⊤ : Opens U) a := evaluatedUnit_apply U a
    _ = E.map (lcRestriction j) (LocallyConstant.const (⊤ : Opens X) a) := rfl
    _ = _ := (congrArg (E.map (lcRestriction j)) (evaluatedUnit_apply X a)).symm

/-- Connected punctured neighborhoods give the isomorphism on the
ordinary rational constant sheaf by actual restriction. -/
theorem constantSheafRestriction_isIso {U X : TopCat.{0}} (j : U ⟶ X) (h : HasConnectedPreimageBasis j) :
    IsIso (constantSheafRestriction j) := by
  have h' : IsIso (lcRestriction j) := lcRestriction_isIso j h
  rw [← isIso_comp_right_iff _ ((rationalSheafPushforward j).map (constantModuleIso U Q).hom),
    constantSheafRestriction_compare j]
  infer_instance

/-- The actual compact restriction image is the kernel of the
puncture boundary for a connected punctured neighborhood basis. -/
theorem compactRestriction_range_eq_punctureKernel {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) {ι : Type} (p : ι → X)
    (hp : ∀ x, x ∉ Set.range p → x ∈ Set.range j)
    (h : HasConnectedPreimageBasis j) :
    (restrictCohomology j hj 1).hom.range = (Mumford.CurveCompactImage.punctureBoundary j hj p).ker :=
  Mumford.CurveCompactImage.compactRestriction_range_eq_punctureKernel j hj p hp
    (Mumford.CurveCompactImage.derivedRestriction_degreeZero_isIso j hj (constantSheafRestriction_isIso j h))

#print axioms constantSheafRestriction_isIso
#print axioms compactRestriction_range_eq_punctureKernel

end

end Mumford.CurveConstantExtension

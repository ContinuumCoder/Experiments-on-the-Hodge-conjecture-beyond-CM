import MumfordUpstream.ClosedCechResolution
import MumfordUpstream.ClosedConstantExtension

/-! The finite closed-cover complex, on the ambient space. Its
augmentation is the direct image from the actual closed union. -/

namespace Mumford.ClosedUnionCechResolution

open OAI CategoryTheory Limits TopologicalSpace Topology Set Opposite
open OAI.Analysis.DifferentialForms.Manifold.CochainAugmentation
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.ClosedCechLocalSections Mumford.ClosedCechSheafRows
open Mumford.ClosedConstantExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

def union : Set X := ⋃ i, Z i

abbrev unionConstants : X.Sheaf (ModuleCat ℂ) :=
  (sheafDirectImage (ClosedConstantExtension.inclusion (union Z))).obj
    (locallyConstantSheaf (TopCat.of (union Z)))

private abbrev unionOpen (U : Opens X) : Opens (union Z) :=
  (Opens.map (ClosedConstantExtension.inclusion (union Z))).obj U

private def toUnionOpen (U : Opens X) (t : Fin 1 → I) :
    C(↥((U : Set X) ∩ intersection Z t), unionOpen Z U) :=
  ⟨fun y => ⟨⟨y.val,mem_iUnion.mpr ⟨t 0,mem_iInter.mp y.property.2 0⟩⟩,y.property.1⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

private def splitRestriction (U : Opens X) :
    LocallyConstant (unionOpen Z U) ℂ →ₗ[ℂ] Sections Z U 1 where
  toFun f t := f.comap (toUnionOpen Z U t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictionRow : unionConstants Z ⟶ rowSheaf Z 1 where
  hom :=
    { app := fun U => ModuleCat.ofHom (splitRestriction Z U.unop)
      naturality := by
        intro U V m
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        funext t
        apply LocallyConstant.ext
        intro y
        rfl }

private theorem restrictionRow_mono : Mono (restrictionRow Z) := by
  apply (TopCat.Sheaf.forget (ModuleCat ℂ) X).mono_of_mono_map
  have (U : (Opens X)ᵒᵖ) : Mono
      (((TopCat.Sheaf.forget (ModuleCat ℂ) X).map (restrictionRow Z)).app U) := by
    change Mono (ModuleCat.ofHom (splitRestriction Z U.unop))
    apply ConcreteCategory.mono_of_injective
    intro f g h
    apply LocallyConstant.ext
    intro y
    obtain ⟨i,hi⟩ := mem_iUnion.mp y.val.property
    let t : Fin 1 → I := fun _ => i
    let x : ↥((U.unop : Set X) ∩ intersection Z t) :=
      ⟨y.val.val,y.property,mem_iInter.mpr fun _ => hi⟩
    exact congrArg (fun a : Sections Z U.unop 1 => a t x) h
  exact NatTrans.mono_of_mono_app _

private theorem restrictionRow_zero : restrictionRow Z ≫ d Z 1 = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change LocallyConstant (unionOpen Z U.unop) ℂ at f
  funext t
  apply LocallyConstant.ext
  intro y
  change (δ Z 1 (splitRestriction Z U.unop f)) t y = 0
  simp only [δ,ClosedCechLocalSections.sum_apply,zsmul_apply,comap_apply]
  have hsum (a : Fin (1 + 1) → ℂ) : (∑ k, a k) = a 0 + a 1 := Fin.sum_univ_two a
  rw [hsum]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul]
  change f ⟨⟨y.val,_⟩,y.property.1⟩ + -f ⟨⟨y.val,_⟩,y.property.1⟩ = 0
  exact add_neg_cancel _

private def restrictFromOpen (U : Opens X) :
    C(unionOpen Z U, ↥((U : Set X) ∩ intersection Z (Fin.elim0 : Fin 0 → I))) :=
  ⟨fun y => ⟨y.val.val,y.property,mem_iInter.mpr fun j => Fin.elim0 j⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem splitRestriction_from_zeroTuple (U : Opens X) (a : Sections Z U 0) :
    splitRestriction Z U ((a Fin.elim0).comap (restrictFromOpen Z U)) = δ Z 0 a := by
  funext t
  apply LocallyConstant.ext
  intro y
  simp only [δ,ClosedCechLocalSections.sum_apply,zsmul_apply,comap_apply]
  have hsum (s : Fin (0 + 1) → ℂ) : (∑ k, s k) = s 0 := Fin.sum_univ_one s
  rw [hsum]
  simp only [Fin.val_zero,pow_zero,one_zsmul]
  have ht : t ∘ (0 : Fin 1).succAbove = Fin.elim0 := Subsingleton.elim _ _
  exact congrArg (fun v : Fin 0 → I =>
    a v ⟨y.val,y.property.1,mem_iInter.mpr fun j => Fin.elim0 j⟩) ht.symm

private theorem exists_zeroOutside [Finite I] (hZ : ∀ i, IsClosed (Z i))
    {U : Opens X} {x : X} (hx : x ∈ U) (hout : x ∉ union Z)
    (n : ℕ) (f : Sections Z U (n + 1)) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ ClosedCechLocalSections.restrict Z h f = 0 := by
  apply exists_restrict_eq_zero_of_atPoint_eq_zero Z hZ hx f
  funext t
  exact (hout (mem_iUnion.mpr ⟨(t 0).val,(t 0).property⟩)).elim

private theorem restrictionRow_exact [Finite I] (hZ : ∀ i, IsClosed (Z i)) :
    (ShortComplex.mk (restrictionRow Z) (d Z 1) (restrictionRow_zero Z)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  intro x
  apply OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.stalk_exact_of_locally_exact
    ((ShortComplex.mk (restrictionRow Z) (d Z 1) (restrictionRow_zero Z)).map
      (TopCat.Sheaf.forget (ModuleCat ℂ) X)) x
  intro U hx f hf
  by_cases h : x ∈ union Z
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨V,hVU,hxV,a,ha⟩ := exists_local_primitive Z hZ hx i hi 0 f hf
    refine ⟨V,hxV,homOfLE hVU,(a Fin.elim0).comap (restrictFromOpen Z V),?_⟩
    exact (splitRestriction_from_zeroTuple Z V a).trans ha
  · obtain ⟨V,hVU,hxV,hV⟩ := exists_zeroOutside Z hZ hx h 0 f
    refine ⟨V,hxV,homOfLE hVU,0,?_⟩
    exact (map_zero (splitRestriction Z V)).trans hV.symm

private theorem rowExact [Finite I] (hZ : ∀ i, IsClosed (Z i)) (n : ℕ) :
    (ShortComplex.mk (d Z (n + 1)) (d Z (n + 2)) (d_squared Z (n + 1))).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  intro x
  apply OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.stalk_exact_of_locally_exact
    ((ShortComplex.mk (d Z (n + 1)) (d Z (n + 2)) (d_squared Z (n + 1))).map
      (TopCat.Sheaf.forget (ModuleCat ℂ) X)) x
  intro U hx f hf
  by_cases h : x ∈ union Z
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨V,hVU,hxV,a,ha⟩ := exists_local_primitive Z hZ hx i hi (n + 1) f hf
    exact ⟨V,hxV,homOfLE hVU,a,ha⟩
  · obtain ⟨V,hVU,hxV,hV⟩ := exists_zeroOutside Z hZ hx h (n + 1) f
    refine ⟨V,hxV,homOfLE hVU,0,?_⟩
    change δ Z (n + 1) (0 : Sections Z V (n + 1)) = _
    refine Eq.trans ?_ hV.symm
    funext t
    apply LocallyConstant.ext
    intro y
    simp [δ]

def augmentation :
    (CochainComplex.single₀ _).obj (unionConstants Z) ⟶ ClosedCechResolution.complex Z :=
  (CochainComplex.fromSingle₀Equiv (ClosedCechResolution.complex Z) (unionConstants Z)).symm
    ⟨restrictionRow Z,by
    rw [ClosedCechResolution.complex_d]
    exact restrictionRow_zero Z⟩

theorem augmentation_quasiIso [Finite I] (hZ : ∀ i, IsClosed (Z i)) :
    QuasiIso (augmentation Z) := by
  let : Mono (restrictionRow Z) := restrictionRow_mono Z
  have hs : restrictionRow Z ≫ (ClosedCechResolution.complex Z).d 0 1 = 0 :=
    (ClosedCechResolution.complex_d Z 0).symm ▸ restrictionRow_zero Z
  have hlim : IsLimit (KernelFork.ofι (restrictionRow Z) hs) := by
    simpa only [ClosedCechResolution.complex_d] using (restrictionRow_exact Z hZ).fIsKernel
  unfold augmentation
  apply cochainAugmentation_quasiIso _ _ _ hlim
  intro n
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (n + 1) (n + 2) from rfl))).2
  let A := (ClosedCechResolution.complex Z).sc' n (n + 1) (n + 2)
  let B := ShortComplex.mk (d Z (n + 1)) (d Z (n + 2)) (d_squared Z (n + 1))
  have e : A ≅ B := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ d Z (n + 1) = (ClosedCechResolution.complex Z).d n (n + 1) ≫ 𝟙 _
        rw [ClosedCechResolution.complex_d,Category.id_comp,Category.comp_id])
    (by change 𝟙 _ ≫ d Z (n + 2) = (ClosedCechResolution.complex Z).d (n + 1) (n + 2) ≫ 𝟙 _
        rw [ClosedCechResolution.complex_d,Category.id_comp,Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm (rowExact Z hZ n)

#print axioms augmentation_quasiIso

end
end Mumford.ClosedUnionCechResolution

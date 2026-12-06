import MumfordUpstream.SectionCohomologyStalkNonvanishing
import MumfordUpstream.SectionCohomologyNaturality
import MumfordUpstream.DerivedExactCochainReadout
import OAI.Algebra.Homology.MapExtendNaturality

/-! Local detection of maps of nonnegative complexes of additive sheaves. -/

namespace MumfordUpstream.SectionCohomologyStalkNonvanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open MumfordUpstream.DerivedExactCochainReadout

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev E (X : TopCat.{0}) (U : Opens X) := supportEvaluation X U
private abbrev N := ComplexShape.embeddingUpNat
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev B (X : TopCat.{0}) := X.Presheaf Ab
private abbrev F (X : TopCat.{0}) := TopCat.Sheaf.forget Ab X
private abbrev P (X : TopCat.{0}) := (F X).mapHomologicalComplex (.up ℕ)
private abbrev ev (X : TopCat.{0}) (U : Opens X) := (evaluation (Opens X)ᵒᵖ Ab).obj (op U)

variable {X : TopCat.{0}} {K L : CochainComplex (A X) ℕ}

local instance sectionAdditive (U : Opens X) : (E X U).Additive := ⟨by intros; rfl⟩

private abbrev H (K : CochainComplex (A X) ℕ) (n : ℕ) :=
  ((P X).obj K).homology n

private def evalHomologyIso (K : CochainComplex (A X) ℕ) (n : ℕ) (U : Opens X) :
    (((E X U).mapHomologicalComplex (.up ℕ)).obj K).homology n ≅ (H K n).obj (op U) := by
  let E₀ := ev X U
  let : E₀.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits E₀ := inferInstanceAs (PreservesFiniteLimits (ev X U))
  let : PreservesFiniteColimits E₀ := inferInstanceAs (PreservesFiniteColimits (ev X U))
  exact (((P X).obj K).sc n).mapHomologyIso E₀

private theorem evalHomologyIso_map (f : K ⟶ L) (n : ℕ) (U : Opens X) :
    homologyMap (((E X U).mapHomologicalComplex (.up ℕ)).map f) n ≫
      (evalHomologyIso L n U).hom =
      (evalHomologyIso K n U).hom ≫ (homologyMap ((P X).map f) n).app (op U) := by
  let E₀ := ev X U
  let : E₀.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits E₀ := inferInstanceAs (PreservesFiniteLimits (ev X U))
  let : PreservesFiniteColimits E₀ := inferInstanceAs (PreservesFiniteColimits (ev X U))
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ n).map ((P X).map f)) E₀

/-- The cohomology map between the section complexes over two nested opens. -/
def restrictSectionComplex (K : CochainComplex (A X) ℕ) {U V : Opens X} (i : V ⟶ U) :
    ((E X U).mapHomologicalComplex (.up ℕ)).obj K ⟶
      ((E X V).mapHomologicalComplex (.up ℕ)).obj K := by
  let a : E X U ⟶ E X V :=
    Functor.whiskerLeft (F X) ((evaluation (Opens X)ᵒᵖ Ab).map i.op)
  exact (a.mapHomologicalComplex (.up ℕ)).app K

private theorem evalHomologyIso_restrict (K : CochainComplex (A X) ℕ) (n : ℕ)
    {U V : Opens X} (i : V ⟶ U) :
    homologyMap (restrictSectionComplex K i) n ≫ (evalHomologyIso K n V).hom =
      (evalHomologyIso K n U).hom ≫ (H K n).map i.op := by
  let E₀ := ev X U
  let E₁ := ev X V
  let : E₀.Additive := ⟨by intros; rfl⟩
  let : E₁.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits E₀ := inferInstanceAs (PreservesFiniteLimits (ev X U))
  let : PreservesFiniteColimits E₀ := inferInstanceAs (PreservesFiniteColimits (ev X U))
  let : PreservesFiniteLimits E₁ := inferInstanceAs (PreservesFiniteLimits (ev X V))
  let : PreservesFiniteColimits E₁ := inferInstanceAs (PreservesFiniteColimits (ev X V))
  let S := ((P X).obj K).sc n
  let t : E₀ ⟶ E₁ := (evaluation (Opens X)ᵒᵖ Ab).map i.op
  let k : S.map E₀ ⟶ S.map E₁ := ⟨t.app S.X₁,t.app S.X₂,t.app S.X₃,
    (t.naturality S.f).symm,(t.naturality S.g).symm⟩
  let e := S.mapHomologyIso E₀
  let e' := S.mapHomologyIso E₁
  let c := S.mapCyclesIso E₀
  let c' := S.mapCyclesIso E₁
  have hc : c.inv ≫ ShortComplex.cyclesMap k = t.app S.cycles ≫ c'.inv := by
    apply (cancel_mono (S.map E₁).iCycles).mp
    rw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
      exactFunctor_mapCyclesIso_inv_iCycles E₀ S, Category.assoc,
      exactFunctor_mapCyclesIso_inv_iCycles E₁ S, t.naturality]
  have h : e.inv ≫ ShortComplex.homologyMap k = t.app S.homology ≫ e'.inv := by
    apply (cancel_epi (E₀.map S.homologyπ)).mp
    rw [← Category.assoc, ← exactFunctor_mapCyclesIso_inv_homologyπ E₀ S, Category.assoc,
      ShortComplex.homologyπ_naturality, ← Category.assoc, hc, Category.assoc,
      exactFunctor_mapCyclesIso_inv_homologyπ E₁ S, ← Category.assoc, ← t.naturality,
      Category.assoc]
  change ShortComplex.homologyMap k ≫ e'.hom = e.hom ≫ t.app S.homology
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, h, Category.assoc, e'.inv_hom_id, Category.comp_id, e.inv_hom_id_assoc]

/-- A section class with nonzero image on every neighborhood of its
chosen center detects the map on the corresponding cohomology sheaves. -/
theorem natHomologyMap_ne_zero_of_local_class (f : K ⟶ L) (n : ℕ)
    (x : X) (U : Opens X) (hx : x ∈ U)
    (a : (((E X U).mapHomologicalComplex (.up ℕ)).obj K).homology n)
    (ha : ∀ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U),
      homologyMap (restrictSectionComplex L i) n
        (homologyMap (((E X U).mapHomologicalComplex (.up ℕ)).map f) n a) ≠ 0) :
    homologyMap f n ≠ 0 := by
  let b := (evalHomologyIso K n U).hom a
  let e := mapExtendCanonicalIso (F X) K N
  let e' := mapExtendCanonicalIso (F X) L N
  have hN : N.f n = (n : ℤ) := rfl
  let d := (((P X).obj K).extendHomologyIso N hN).inv ≫ homologyMap e.inv (n : ℤ)
  let d' := (((P X).obj L).extendHomologyIso N hN).inv ≫ homologyMap e'.inv (n : ℤ)
  let p := homologyMap ((P X).map f) n
  let q := homologyMap (((F X).mapHomologicalComplex (.up ℤ)).map (extendMap f N)) (n : ℤ)
  have hNat : p ≫ d' = d ≫ q := by
    have h₀ := (extendHomologyIso_hom_naturality ((P X).map f) N hN)
    have h₁ := OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
      (F X) f N
    have h₂ := congrArg (fun a => homologyMap a (n : ℤ)) h₁
    rw [homologyMap_comp,homologyMap_comp] at h₂
    let a := (((P X).obj K).extendHomologyIso N hN)
    let b := (((P X).obj L).extendHomologyIso N hN)
    have h₃ : p ≫ b.inv = a.inv ≫ homologyMap (extendMap ((P X).map f) N) (n : ℤ) := by
      apply (cancel_mono b.hom).mp
      rw [Category.assoc,b.inv_hom_id,Category.comp_id,Category.assoc,h₀,a.inv_hom_id_assoc]
    change p ≫ b.inv ≫ homologyMap e'.inv (n : ℤ) =
      (a.inv ≫ homologyMap e.inv (n : ℤ)) ≫ q
    rw [← Category.assoc p,h₃,Category.assoc,Category.assoc,h₂]
  have hq : homologyMap (extendMap f N) (n : ℤ) ≠ 0 := by
    apply homologyMap_ne_zero_of_local_class (extendMap f N) (n : ℤ) x U hx (d.app (op U) b)
    intro V hV i hzero
    have h₀ := ConcreteCategory.congr_hom (congrArg (fun x => x.app (op U)) hNat) b
    change d'.app (op U) (p.app (op U) b) = q.app (op U) (d.app (op U) b) at h₀
    have h₁ := ConcreteCategory.congr_hom (d'.naturality i.op) (p.app (op U) b)
    have h₂ := ConcreteCategory.congr_hom (evalHomologyIso_map f n U) a
    have h₃ := ConcreteCategory.congr_hom (evalHomologyIso_restrict L n i)
      (homologyMap (((E X U).mapHomologicalComplex (.up ℕ)).map f) n a)
    apply ha V hV i
    apply (ConcreteCategory.bijective_of_isIso (evalHomologyIso L n V).hom).1
    rw [map_zero]
    have hd := (ConcreteCategory.bijective_of_isIso (d'.app (op V))).1
    apply hd
    rw [map_zero]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₀ h₁ h₂ h₃
    rw [h₃,h₂]
    change d'.app (op V) ((H L n).map i.op (p.app (op U) b)) = 0
    rw [h₁,h₀]
    exact hzero
  intro hf
  exact hq ((cancel_mono (L.extendHomologyIso N hN).hom).mp (by
    rw [extendHomologyIso_hom_naturality,hf,comp_zero,zero_comp]))

#print axioms natHomologyMap_ne_zero_of_local_class

end
end MumfordUpstream.SectionCohomologyStalkNonvanishing

import MumfordUpstream.ClosedComplexConstantScalar
import MumfordUpstream.ResidueTriangleScalarNaturality
import MumfordUpstream.DerivedTriangleResidueEpi

/-! A scalar-compatible comparison of residue triangles induces a
nonzero uniform coefficient on a connected divisor. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.SingleDegreeNormalization
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
variable {D X : TopCat.{0}} (i : D ⟶ X) [ConnectedSpace D] [HasDerivedCategory (A X)]

private abbrev H := DerivedCategory.Plus.homologyFunctor (A X) 1
private abbrev F := DerivedCategory.Plus.singleFunctor (A X) 1
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev C := (P i).obj ((sheafForget D).obj (locallyConstantSheaf D))
private abbrev S := (F (X := X)).obj (C i)
private abbrev sc (a : ℂ) := (P i).map (locallyConstantComplexScalar D a)

theorem residueTriangle_comparison_nonzeroScalar_of_secondArrows
    (hi : Topology.IsInducing i)
    (R T : Triangle (DerivedCategory.Plus (A X))) (hR : R ∈ distTriang _) (hT : T ∈ distTriang _)
    [R.obj₃.IsLE 1] [T.obj₃.IsLE 1] [T.obj₃.IsGE 1]
    [Epi ((H (X := X)).map R.mor₂)] [Mono ((H (X := X)).map T.mor₂)]
    (a : R.obj₁ ⟶ T.obj₁) (b : R.obj₂ ⟶ T.obj₂)
    (hab : R.mor₁ ≫ b = a ≫ T.mor₁) (hb : (H (X := X)).map b ≠ 0)
    (r : R.obj₃ ≅ S i) (t : S i ≅ T.obj₃)
    (φ₂ : ℂ → (R.obj₂ ⟶ R.obj₂)) (φ₃ : ℂ → (R.obj₃ ⟶ R.obj₃))
    (ψ₂ : ℂ → (T.obj₂ ⟶ T.obj₂)) (ψ₃ : ℂ → (T.obj₃ ⟶ T.obj₃))
    (hφ₂ : ∀ s, φ₂ s ≫ R.mor₂ = R.mor₂ ≫ φ₃ s)
    (hψ₂ : ∀ s, ψ₂ s ≫ T.mor₂ = T.mor₂ ≫ ψ₃ s)
    (h₂ : ∀ s, φ₂ s ≫ b = b ≫ ψ₂ s)
    (hφ : ∀ s, φ₃ s ≫ r.hom = r.hom ≫ (F (X := X)).map (sc i s))
    (hψ : ∀ s, (F (X := X)).map (sc i s) ≫ t.hom = t.hom ≫ ψ₃ s) :
    ∃ s : ℂ, s ≠ 0 ∧
      R.mor₂ ≫ r.hom ≫ (F (X := X)).map (sc i s) ≫ t.hom = b ≫ T.mor₂ := by
  let H₀ := H (X := X)
  let F₀ := F (X := X)
  let k := completeDistinguishedTriangleMorphism R T hR hT a b hab
  let z := r.inv ≫ k.hom₃ ≫ t.inv
  have hk : R.mor₂ ≫ k.hom₃ = b ≫ T.mor₂ := k.comm₂
  have hz : z ≠ 0 := by
    intro hz
    have hk₀ : r.hom ≫ z ≫ t.hom = k.hom₃ := by
      dsimp only [z]
      simp only [Category.assoc,r.hom_inv_id_assoc,t.inv_hom_id,Category.comp_id]
    rw [hz,zero_comp,comp_zero] at hk₀
    have h := congrArg H₀.map hk
    rw [← hk₀,comp_zero,H₀.map_zero,H₀.map_comp] at h
    exact hb ((cancel_mono (H₀.map T.mor₂)).mp (h.symm.trans zero_comp.symm))
  let : F₀.Full := Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso (A X) 1)
  let g := F₀.preimage z
  have hg : F₀.map g = z := Functor.map_preimage _ _
  have hfg {u v : C i ⟶ C i} (h : F₀.map u = F₀.map v) : u = v := by
    let e := (singleCohomologyIso (A X) 1).hom
    have hu : H₀.map (F₀.map u) ≫ e.app (C i) = e.app (C i) ≫ u := e.naturality u
    have hv : H₀.map (F₀.map v) ≫ e.app (C i) = e.app (C i) ≫ v := e.naturality v
    rw [h,hv] at hu
    exact (cancel_epi (e.app (C i))).mp hu.symm
  have hgne : g ≠ 0 := by
    intro h
    apply hz
    rw [← hg,h,F₀.map_zero]
  have hLin (s : ℂ) : sc i s ≫ g = g ≫ sc i s := by
    apply hfg
    rw [F₀.map_comp,F₀.map_comp,hg]
    have h := residueTriangle_thirdArrow_natural_of_secondArrows R T b k.hom₃
      (φ₂ s) (φ₃ s) (ψ₂ s) (ψ₃ s) (hφ₂ s) (hψ₂ s) hk (h₂ s)
    have h₀ : F₀.map (sc i s) ≫ r.inv = r.inv ≫ φ₃ s := by
      apply (cancel_mono r.hom).mp
      rw [Category.assoc,r.inv_hom_id,Category.comp_id,Category.assoc,hφ,r.inv_hom_id_assoc]
    have h₁ : ψ₃ s ≫ t.inv = t.inv ≫ F₀.map (sc i s) := by
      apply (cancel_mono t.hom).mp
      rw [Category.assoc,t.inv_hom_id,Category.comp_id,Category.assoc,hψ,t.inv_hom_id_assoc]
    dsimp only [z]
    rw [← Category.assoc,h₀,Category.assoc,← Category.assoc (φ₃ s),h,
      Category.assoc,Category.assoc,h₁,← Category.assoc r.inv]
    simp only [Category.assoc]
  obtain ⟨s,hs,he⟩ := closedComplexConstant_eq_scalar i hi g hgne hLin
  have hm : r.hom ≫ F₀.map g ≫ t.hom = k.hom₃ := by
    rw [hg]
    simp only [z,Category.assoc,r.hom_inv_id_assoc,t.inv_hom_id,Category.comp_id]
  refine ⟨s,hs,?_⟩
  change g = sc i s at he
  change R.mor₂ ≫ r.hom ≫ F₀.map (sc i s) ≫ t.hom = _
  rw [← he]
  exact ((congrArg (R.mor₂ ≫ ·) hm).trans hk)

theorem residueTriangle_comparison_nonzeroScalar
    (hi : Topology.IsInducing i)
    (R T : Triangle (DerivedCategory.Plus (A X))) (hR : R ∈ distTriang _) (hT : T ∈ distTriang _)
    [R.obj₃.IsLE 1] [T.obj₃.IsLE 1] [T.obj₃.IsGE 1]
    [Epi ((H (X := X)).map R.mor₂)] [Mono ((H (X := X)).map T.mor₂)]
    (a : R.obj₁ ⟶ T.obj₁) (b : R.obj₂ ⟶ T.obj₂)
    (hab : R.mor₁ ≫ b = a ≫ T.mor₁) (hb : (H (X := X)).map b ≠ 0)
    (r : R.obj₃ ≅ S i) (t : S i ≅ T.obj₃)
    (φ : ℂ → (R ⟶ R)) (ψ : ℂ → (T ⟶ T))
    (h₂ : ∀ s, (φ s).hom₂ ≫ b = b ≫ (ψ s).hom₂)
    (hφ : ∀ s, (φ s).hom₃ ≫ r.hom = r.hom ≫ (F (X := X)).map (sc i s))
    (hψ : ∀ s, (F (X := X)).map (sc i s) ≫ t.hom = t.hom ≫ (ψ s).hom₃) :
    ∃ s : ℂ, s ≠ 0 ∧
      R.mor₂ ≫ r.hom ≫ (F (X := X)).map (sc i s) ≫ t.hom = b ≫ T.mor₂ :=
  residueTriangle_comparison_nonzeroScalar_of_secondArrows i hi R T hR hT a b hab hb r t
    (fun s => (φ s).hom₂) (fun s => (φ s).hom₃) (fun s => (ψ s).hom₂) (fun s => (ψ s).hom₃)
    (fun s => (φ s).comm₂.symm) (fun s => (ψ s).comm₂.symm) h₂ hφ hψ

#print axioms residueTriangle_comparison_nonzeroScalar

end
end MumfordUpstream.LogarithmicMeridian

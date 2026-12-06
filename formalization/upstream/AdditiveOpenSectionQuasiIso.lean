import MumfordUpstream.LocalSupportInjective
import OAI.Algebra.Homology.MapExtendNaturality

/-! Exactness of sections on an arbitrary open for a comparison
between two bounded-below termwise flasque resolutions. -/

namespace MumfordUpstream.AdditiveOpenSectionQuasiIso

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev ev := supportEvaluation
private abbrev G (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance (X : TopCat.{0}) (U : Opens X) : (ev X U).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive := ⟨by intros; rfl⟩

theorem additiveSections_quasiIso {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex (A X) ℤ} (f : K ⟶ L) [QuasiIso f]
    (a b : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE b]
    (hK : ∀ i, (K.X i).IsFlasque) (hL : ∀ i, (L.X i).IsFlasque) :
    QuasiIso (((ev X U).mapHomologicalComplex (.up ℤ)).map f) := by
  let Y := (Opens.toTopCat X).obj U
  let P := U.isOpenEmbedding.sheafPullback Ab
  let : P.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U
  let P₀ := P.mapHomologicalComplex (.up ℤ)
  let d := P₀.map f
  let : QuasiIso d := OpenRestriction.TopCat.openSheafRestriction_map_quasiIso X U f
  let : CochainComplex.IsStrictlyGE (P₀.obj K) a := inferInstance
  let : CochainComplex.IsStrictlyGE (P₀.obj L) b := inferInstance
  let : (G Y).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let Q := (G Y).mapHomologicalComplex (.up ℤ)
  let : QuasiIso (Q.map d) :=
    FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex_map_quasiIso d a b
      (fun n => by let := hK n; exact OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (K.X n))
      (fun n => by let := hL n; exact OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (L.X n))
  have hTop : U.isOpenEmbedding.functor.obj ⊤ = U := by
    ext x
    simp
  let e : P ⋙ G Y ≅ ev X U :=
    Functor.isoWhiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) Ab)
      ((evaluation (Opens X)ᵒᵖ Ab).mapIso (eqToIso (congrArg op hTop)))
  let η := NatIso.mapHomologicalComplex e (.up ℤ)
  let R := (ev X U).mapHomologicalComplex (.up ℤ)
  have h : Q.map d ≫ (η.app L).hom = (η.app K).hom ≫ R.map f := by
    exact η.hom.naturality f
  let : QuasiIso ((η.app K).hom ≫ R.map f) := h ▸ inferInstanceAs (QuasiIso (Q.map d ≫ (η.app L).hom))
  exact quasiIso_of_comp_left (η.app K).hom (R.map f)

theorem additiveNatSections_quasiIso {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex (A X) ℕ} (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ i, (K.X i).IsFlasque) (hL : ∀ i, (L.X i).IsFlasque) :
    QuasiIso (((ev X U).mapHomologicalComplex (.up ℕ)).map f) := by
  let e := ComplexShape.embeddingUpNat
  let F := ev X U
  let F₀ := F.mapHomologicalComplex (.up ℕ)
  let F₁ := F.mapHomologicalComplex (.up ℤ)
  let g := extendMap f e
  let : QuasiIso g := (quasiIso_extendMap_iff f e).mpr inferInstance
  let h₀ := FlasqueExtendNat.TopCat.extendNat_term_isFlasque K hK
  let h₁ := FlasqueExtendNat.TopCat.extendNat_term_isFlasque L hL
  let : QuasiIso (F₁.map g) := additiveSections_quasiIso U g 0 0 h₀ h₁
  let a := mapExtendCanonicalIso F K e
  let b := mapExtendCanonicalIso F L e
  have h : F₁.map g ≫ b.hom = a.hom ≫ extendMap (F₀.map f) e :=
    mapExtendCanonicalIso_naturality F K e f
  let : QuasiIso (a.hom ≫ extendMap (F₀.map f) e) := h ▸ inferInstanceAs (QuasiIso (F₁.map g ≫ b.hom))
  exact (quasiIso_extendMap_iff _ e).mp (quasiIso_of_comp_left a.hom _)

#print axioms additiveSections_quasiIso
#print axioms additiveNatSections_quasiIso

end
end MumfordUpstream.AdditiveOpenSectionQuasiIso

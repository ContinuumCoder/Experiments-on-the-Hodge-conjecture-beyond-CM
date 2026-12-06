import MumfordUpstream.DerivedCochainSheafificationReadout
import MumfordUpstream.RelativeSheafRationalComplex

/-! On every open the same relative cochain presheaf computes the
supported singular complex, with the original section maps. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.DerivedCochainSheafificationReadout
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev c := ComplexShape.up ℕ
private abbrev z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev F (K : Type) [Field K] := (forget₂ (ModuleCat.{0} K) Ab).mapHomologicalComplex c
private abbrev E (X : TopCat.{0}) (W : Opens X) := supportEvaluation X W

variable (X : TopCat.{0}) (O : Opens X) (K : Type) [Field K]

private abbrev P := relativeCochainPresheaf (ModuleCat.of K K) X (O : Set X) ⋙ F K
private abbrev Y := additiveSingularSupport X O K

/-- Ordinary additive relative cochains on every ambient open, extended
to integer degrees. -/
abbrev relativeAdditiveCochainPresheaf := P X O K ⋙ e.extendFunctor Ab

private abbrev iso (W : Opens X) := mapExtendCanonicalIso (E X W) (Y X O K) e
private abbrev asMap (W : Opens X) := extendMap (relativeToAdditiveSupport X O W K) e ≫ (iso X O K W).inv

/-- The actual local relative cochains map to sections of the supported
singular sheaf complex in all integer degrees. -/
def relativeCochainToSupportedPresheaf :
    relativeAdditiveCochainPresheaf X O K ⟶ sectionComplexPresheaf ((Y X O K).extend e) where
  app W := asMap X O K W.unop
  naturality W V j := by
    let A : Opens X := W.unop
    let B : Opens X := V.unop
    let f : B ⟶ A := j.unop
    let u := supportEvaluationRestriction X f
    let v := (u.mapHomologicalComplex z).app ((Y X O K).extend e)
    let w := (u.mapHomologicalComplex c).app (Y X O K)
    let a := relativeToAdditiveSupport X O A K
    let b := relativeToAdditiveSupport X O B K
    let h₀ := iso X O K A
    let h₁ := iso X O K B
    let p : (P X O K).obj W ⟶ (P X O K).obj V := (P X O K).map j
    have h : p ≫ b = a ≫ w := relativeToAdditiveSupport_restrict X O K f
    have h' : v ≫ h₁.hom = h₀.hom ≫ extendMap w e :=
      mapExtendCanonicalIso_natTrans (E X A) (Y X O K) e u
    have hv : h₀.inv ≫ v = extendMap w e ≫ h₁.inv := by
      apply (cancel_mono h₁.hom).mp
      rw [Category.assoc,h',h₀.inv_hom_id_assoc,Category.assoc,h₁.inv_hom_id,Category.comp_id]
    let G := e.extendFunctor Ab
    change G.map p ≫ (G.map b ≫ h₁.inv) = (G.map a ≫ h₀.inv) ≫ v
    rw [← G.map_comp_assoc,h,G.map_comp_assoc,Category.assoc,hv]
    rfl

theorem relativeCochainToSupportedPresheaf_quasiIso [CharZero K] [MetrizableSpace X] (W : Opens X) :
    QuasiIso ((relativeCochainToSupportedPresheaf X O K).app (op W)) := by
  let g := relativeToAdditiveSupport X O W K
  let : QuasiIso g := relativeToAdditiveSupport_quasiIso X O W K
  change QuasiIso (extendMap g e ≫ (iso X O K W).inv)
  infer_instance

#print axioms relativeCochainToSupportedPresheaf_quasiIso

end
end MumfordUpstream.RelativeSheafRationalComplex

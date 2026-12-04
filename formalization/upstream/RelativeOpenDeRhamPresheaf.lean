import MumfordUpstream.RelativeOpenDeRhamCone

/-! Restriction of a pair to all smaller ambient opens, compatible
with smooth integration and restriction to smooth singular simplices. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory Opposite TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor C
private abbrev OpenComplex (X : TopCat.{0}) := X.Presheaf (CochainComplex C ℕ)

variable {X : TopCat.{0}}

private abbrev openPairRestriction (P : OpenComplex X) (O U : Opens X) :=
  P.map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op

private abbrev complementRestriction {U V : (Opens X)ᵒᵖ}
    (O : Opens X) (i : U ⟶ V) : op (unop U ⊓ O) ⟶ op (unop V ⊓ O) :=
  (homOfLE (inf_le_inf_right O i.unop.le)).op

private theorem openPairRestriction_natural (P : OpenComplex X) (O : Opens X)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    extend.map (openPairRestriction P O (unop U)) ≫ extend.map (P.map (complementRestriction O i)) =
      extend.map (P.map i) ≫ extend.map (openPairRestriction P O (unop V)) := by
  simp only [← Functor.map_comp]
  exact congrArg (fun f => extend.map (P.map f)) (Subsingleton.elim _ _)

private def coneFunctor : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj f := CochainComplex.mappingCone f.hom
  map f := CochainComplex.mappingCone.map _ _ f.left f.right f.w.symm
  map_id f := CochainComplex.mappingCone.map_id f.hom
  map_comp f g := CochainComplex.mappingCone.map_comp _ _ _ _ _ f.w.symm _ _ g.w.symm

private def openPairArrowPresheaf (P : OpenComplex X) (O : Opens X) :
    X.Presheaf (Arrow (CochainComplex C ℤ)) where
  obj U := Arrow.mk (extend.map (openPairRestriction P O (unop U)))
  map i := Arrow.homMk
    (extend.map (P.map i)) (extend.map (P.map (complementRestriction O i)))
    (openPairRestriction_natural P O i).symm
  map_id U := by
    have hi : complementRestriction O (𝟙 U) = 𝟙 (op (unop U ⊓ O)) := Subsingleton.elim _ _
    apply Arrow.hom_ext
    · change extend.map (P.map (𝟙 U)) = 𝟙 _
      rw [P.map_id, extend.map_id]
    · change extend.map (P.map (complementRestriction O (𝟙 U))) = 𝟙 _
      rw [hi, P.map_id, extend.map_id]
  map_comp i j := by
    have hcomp : complementRestriction O (i ≫ j) =
        complementRestriction O i ≫ complementRestriction O j := Subsingleton.elim _ _
    apply Arrow.hom_ext
    · change extend.map (P.map (i ≫ j)) = extend.map (P.map i) ≫ extend.map (P.map j)
      rw [P.map_comp, extend.map_comp]
    · change extend.map (P.map (complementRestriction O (i ≫ j))) =
        extend.map (P.map (complementRestriction O i)) ≫ extend.map (P.map (complementRestriction O j))
      rw [hcomp, P.map_comp, extend.map_comp]

private def openPairArrowMap {P Q : OpenComplex X} (a : P ⟶ Q) (O : Opens X) :
    openPairArrowPresheaf P O ⟶ openPairArrowPresheaf Q O where
  app U := Arrow.homMk
    (extend.map (a.app U)) (extend.map (a.app (op (unop U ⊓ O))))
    (by
      change extend.map (a.app U) ≫ extend.map (openPairRestriction Q O (unop U)) =
        extend.map (openPairRestriction P O (unop U)) ≫ extend.map (a.app (op (unop U ⊓ O)))
      symm
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => extend.map f)
        (a.naturality (homOfLE (inf_le_left : unop U ⊓ O ≤ unop U)).op))
  naturality U V i := by
    apply Arrow.hom_ext
    · change extend.map (P.map i) ≫ extend.map (a.app V) =
        extend.map (a.app U) ≫ extend.map (Q.map i)
      rw [← Functor.map_comp, ← Functor.map_comp, a.naturality]
    · change extend.map (P.map (complementRestriction O i)) ≫
          extend.map (a.app (op (unop V ⊓ O))) =
        extend.map (a.app (op (unop U ⊓ O))) ≫ extend.map (Q.map (complementRestriction O i))
      rw [← Functor.map_comp, ← Functor.map_comp, a.naturality]

/-- The restriction cones form an actual presheaf of cochain complexes. -/
def openPairConePresheaf (P : OpenComplex X) (O : Opens X) :
    X.Presheaf (CochainComplex C ℤ) :=
  openPairArrowPresheaf P O ⋙ coneFunctor

/-- Natural maps of the two absolute presheaves induce natural maps of
the supported presheaves without additional choices. -/
def openPairConeMap {P Q : OpenComplex X} (a : P ⟶ Q) (O : Opens X) :
    openPairConePresheaf P O ⟶ openPairConePresheaf Q O :=
  Functor.whiskerRight (openPairArrowMap a O) coneFunctor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual support comparison via integration, now as a morphism
of presheaves on the ambient Euclidean chart. -/
def integratePresheaf (O : Opens E) :
    openPairConePresheaf (X := TopCat.of E) (OpenDeRham.openManifoldDeRhamPresheaf E E) O ⟶
      openPairConePresheaf (ManifoldSmoothPresheaf.manifoldSmoothCochainPresheaf E E coeff) O :=
  openPairConeMap (X := TopCat.of E) (ManifoldOpenIntegration.manifoldOpenIntegrationNat E E) O

/-- The ordinary-to-smooth singular comparison on restriction cones. -/
def restrictToSmoothPresheaf (O : Opens E) :
    openPairConePresheaf ((Opens.toTopCat (TopCat.of E)).op ⋙ Functor.singularCochainsFunctor coeff) O ⟶
      openPairConePresheaf (ManifoldSmoothPresheaf.manifoldSmoothCochainPresheaf E E coeff) O :=
  openPairConeMap (ManifoldSmoothPresheaf.manifoldSmoothRestrictionNatTrans E E coeff) O

@[simp] theorem integratePresheaf_app (U O : Opens E) :
    (integratePresheaf O).app (op U) = integrate U O := rfl

@[simp] theorem restrictToSmoothPresheaf_app (U O : Opens E) :
    (restrictToSmoothPresheaf O).app (op U) = restrictToSmooth U O := rfl

#print axioms openPairConeMap
#print axioms integratePresheaf_app
#print axioms restrictToSmoothPresheaf_app

end
end MumfordUpstream.RelativeOpenDeRhamCone

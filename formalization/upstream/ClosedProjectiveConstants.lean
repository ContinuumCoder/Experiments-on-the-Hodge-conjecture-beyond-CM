import MumfordUpstream.ClosedProjectiveDeRhamColumn
import MumfordUpstream.LocallyConstantDisjointCover
import MumfordUpstream.HilbertComponentPaths

/-! Constant sheaf sections on the integral components of an actual
smooth projective presentation, over each open of the ambient space. -/

namespace MumfordUpstream.ClosedProjectiveDeRhamColumn

open AlgebraicGeometry CategoryTheory Limits Opposite Set TopologicalSpace Topology
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Variety := OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

variable {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)

private abbrev pointMap {S T : Over (Spec (.of ℂ))} (f : S ⟶ T) := schemeComplexPointsFunctor.map f

private abbrev componentInclusion (i : irreducibleComponents P.carrier) := pointMap (Image.inclusion P i)

private theorem componentInclusion_range (i : irreducibleComponents P.carrier) :
    range (componentInclusion i) = schemeComplexPoints.underlying ⁻¹' i.val := by
  change range (schemeComplexPoints.map (Image.inclusion P i)) = _
  let : IsClosedImmersion (Image.inclusion P i).left :=
    inferInstanceAs (IsClosedImmersion (P.componentInclusion i))
  rw [MumfordUpstream.schemeComplexPoints_range_closedImmersion]
  change (fun x : schemeComplexPoints P.toOver => x.underlying) ⁻¹' range (P.componentInclusion i) = _
  rw [P.componentInclusion_range]

private theorem componentInclusion_open (i : irreducibleComponents P.carrier) :
    IsOpenEmbedding (componentInclusion i) := by
  let : IsOpenImmersion (Image.inclusion P i).left :=
    inferInstanceAs (IsOpenImmersion (P.componentInclusion i))
  exact schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (Image.inclusion P i)

private theorem componentInclusion_disjoint :
    Pairwise (fun i j : irreducibleComponents P.carrier =>
      Disjoint (range (componentInclusion i)) (range (componentInclusion j))) := by
  intro i j hij
  rw [componentInclusion_range,componentInclusion_range]
  apply Disjoint.preimage
  have hd := P.componentInclusionsOfStalkDomains_disjoint P.stalk_isDomain hij
  change Disjoint (P.componentInclusion i).opensRange (P.componentInclusion j).opensRange at hd
  rw [← Opens.coe_disjoint] at hd
  change Disjoint (range (P.componentInclusion i)) (range (P.componentInclusion j)) at hd
  rwa [P.componentInclusion_range,P.componentInclusion_range] at hd

private theorem componentInclusion_cover (x : schemeComplexPoints P.toOver) :
    ∃ i : irreducibleComponents P.carrier, x ∈ range (componentInclusion i) := by
  have h : x.underlying ∈ ⋃₀ irreducibleComponents P.carrier := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨S,hS,hx⟩ := mem_sUnion.mp h
  exact ⟨⟨S,hS⟩,(componentInclusion_range ⟨S,hS⟩).symm ▸ hx⟩

private abbrev V (U : Opens W.analyticSpace) := (Opens.map (pointMap f)).obj U

private abbrev Vi (U : Opens W.analyticSpace) (i : irreducibleComponents P.carrier) :=
  (Opens.map (componentPointsMap f i)).obj U

private theorem componentInclusion_over (i : irreducibleComponents P.carrier) :
    componentInclusion i ≫ pointMap f = componentPointsMap f i :=
  (schemeComplexPointsFunctor.map_comp _ _).symm

private def openInclusion (U : Opens W.analyticSpace) (i : irreducibleComponents P.carrier) :
    C(Vi f U i,V f U) := by
  have h (x : Vi f U i) : pointMap f (componentInclusion i x.val) ∈ U := by
    change (componentInclusion i ≫ pointMap f) x.val ∈ U
    exact (componentInclusion_over f i).symm ▸ x.property
  exact ⟨fun x => ⟨componentInclusion i x.val,h x⟩,
    ((componentInclusion i).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem openInclusion_open (U : Opens W.analyticSpace) (i : irreducibleComponents P.carrier) :
    IsOpenEmbedding (openInclusion f U i) := by
  let h := componentInclusion_open i
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(openInclusion f U i).continuous,?_ ,?_⟩
  · intro x y he
    exact Subtype.ext (h.injective (congrArg Subtype.val he))
  · intro A hA
    let T := componentInclusion i '' (Subtype.val '' A)
    have ho : IsOpen T :=
      h.isOpenMap _ ((Vi f U i).isOpen.isOpenMap_subtype_val _ hA)
    have hT : openInclusion f U i '' A = Subtype.val ⁻¹' T := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.val,⟨y,hy,rfl⟩,rfl⟩
      · rintro ⟨z,⟨y,hy,rfl⟩,hez⟩
        exact ⟨y,hy,Subtype.ext hez⟩
    rw [hT]
    exact ho.preimage continuous_subtype_val

private theorem openInclusion_disjoint (U : Opens W.analyticSpace) :
    Pairwise (fun i j : irreducibleComponents P.carrier =>
      Disjoint (range (openInclusion f U i)) (range (openInclusion f U j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact Set.disjoint_left.mp (componentInclusion_disjoint hij)
    (show x.val ∈ range (componentInclusion i) from ⟨u.val,congrArg Subtype.val hu⟩)
    (show x.val ∈ range (componentInclusion j) from ⟨v.val,congrArg Subtype.val hv⟩)

private theorem openInclusion_cover (U : Opens W.analyticSpace) (x : V f U) :
    ∃ i : irreducibleComponents P.carrier, x ∈ range (openInclusion f U i) := by
  obtain ⟨i,y,hy⟩ := componentInclusion_cover x.val
  have hyU : y ∈ Vi f U i := by
    change componentPointsMap f i y ∈ U
    rw [← componentInclusion_over f i]
    change pointMap f (componentInclusion i y) ∈ U
    rw [hy]
    exact x.property
  exact ⟨i,⟨y,hyU⟩,Subtype.ext hy⟩

def componentSectionsEquiv (U : Opens W.analyticSpace) :
    LocallyConstant (V f U) ℂ ≃ₗ[ℂ]
      (∀ i : irreducibleComponents P.carrier, LocallyConstant (Vi f U i) ℂ) :=
  Mumford.LocallyConstantDisjointCover.sectionsEquiv (fun i => Vi f U i) (openInclusion f U)
    (openInclusion_open f U) (openInclusion_disjoint f U) (openInclusion_cover f U)

abbrev stratumConstants : FormSheaves (schemeComplexPointsFunctor.obj W.toOver) :=
  (sheafDirectImage (pointMap f)).obj (locallyConstantSheaf (schemeComplexPointsFunctor.obj P.toOver))

def componentConstantProjection (i : irreducibleComponents P.carrier) :
    stratumConstants f ⟶ componentConstants f i where
  hom :=
    { app := fun U => ModuleCat.ofHom {
        toFun := fun a : LocallyConstant (V f U.unop) ℂ => a.comap (openInclusion f U.unop i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      naturality := by
        intro U T m
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply LocallyConstant.ext
        intro x
        rfl }

private def restrictConstant (U : Opens W.analyticSpace)
    {A : FormSheaves (schemeComplexPointsFunctor.obj W.toOver)}
    (g : ∀ i, A ⟶ componentConstants f i) (a : A.obj.obj (op U)) :
    ∀ i, LocallyConstant (Vi f U i) ℂ :=
  fun i => (g i).hom.app (op U) a

private theorem componentSectionsEquiv_symm_apply (U : Opens W.analyticSpace)
    (s : ∀ i, LocallyConstant (Vi f U i) ℂ) (i : irreducibleComponents P.carrier)
    (x : Vi f U i) :
    (componentSectionsEquiv f U).symm s (openInclusion f U i x) = s i x := by
  have h := (componentSectionsEquiv f U).apply_symm_apply s
  exact congrArg (fun a : ∀ i, LocallyConstant (Vi f U i) ℂ => a i x) h

def componentConstantsLift {A : FormSheaves (schemeComplexPointsFunctor.obj W.toOver)}
    (g : ∀ i, A ⟶ componentConstants f i) : A ⟶ stratumConstants f where
  hom :=
    { app := fun U => ModuleCat.ofHom ((componentSectionsEquiv f U.unop).symm.toLinearMap.comp {
          toFun := restrictConstant f U.unop g
          map_add' := by intro a b; funext i; exact map_add ((g i).hom.app U).hom a b
          map_smul' := by
            intro c a
            funext i
            rw [RingHom.id_apply]
            exact map_smul ((g i).hom.app U).hom c a })
      naturality := by
        intro U T m
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply (componentSectionsEquiv f T.unop).injective
        funext i
        apply LocallyConstant.ext
        intro x
        let y : Vi f U.unop i := ⟨x.val,m.unop.le x.property⟩
        change (componentSectionsEquiv f T.unop).symm (restrictConstant f T.unop g (A.obj.map m a))
              (openInclusion f T.unop i x) =
          (componentSectionsEquiv f U.unop).symm (restrictConstant f U.unop g a) (openInclusion f U.unop i y)
        rw [componentSectionsEquiv_symm_apply,componentSectionsEquiv_symm_apply]
        have h := ConcreteCategory.congr_hom ((g i).hom.naturality m) a
        exact congrArg (fun b : LocallyConstant (Vi f T.unop i) ℂ => b x) h }

@[reassoc, simp]
theorem componentConstantsLift_π {A : FormSheaves (schemeComplexPointsFunctor.obj W.toOver)}
    (g : ∀ i, A ⟶ componentConstants f i) (i : irreducibleComponents P.carrier) :
    componentConstantsLift f g ≫ componentConstantProjection f i = g i := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LocallyConstant.ext
  intro x
  exact componentSectionsEquiv_symm_apply f U.unop (restrictConstant f U.unop g a) i x

theorem componentConstant_hom_ext {A : FormSheaves (schemeComplexPointsFunctor.obj W.toOver)}
    (g h : A ⟶ stratumConstants f)
    (he : ∀ i, g ≫ componentConstantProjection f i = h ≫ componentConstantProjection f i) : g = h := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply (componentSectionsEquiv f U.unop).injective
  funext i
  change ((g ≫ componentConstantProjection f i).hom.app U) a =
    ((h ≫ componentConstantProjection f i).hom.app U) a
  exact ConcreteCategory.congr_hom (congrArg (fun z => z.hom.app U) (he i)) a

def componentConstantsFan : Fan (componentConstants f) :=
  Fan.mk (stratumConstants f) (componentConstantProjection f)

def componentConstantsFan_isLimit : IsLimit (componentConstantsFan f) := by
  refine Fan.IsLimit.mk _ (fun s => componentConstantsLift f (fun i => s.π.app ⟨i⟩)) ?_ ?_
  · intro s i
    exact componentConstantsLift_π f _ i
  · intro s g hg
    apply componentConstant_hom_ext f
    intro i
    rw [componentConstantsLift_π]
    exact hg i

def stratumConstantsIso : stratumConstants f ≅ constantsColumn f :=
  IsLimit.conePointUniqueUpToIso (componentConstantsFan_isLimit f) (limit.isLimit _)

@[reassoc, simp]
theorem stratumConstantsIso_hom_π (i : irreducibleComponents P.carrier) :
    (stratumConstantsIso f).hom ≫ Pi.π (componentConstants f) i = componentConstantProjection f i :=
  (limit.isLimit (Discrete.functor (componentConstants f))).fac (componentConstantsFan f) ⟨i⟩

#print axioms componentSectionsEquiv
#print axioms stratumConstantsIso

end
end MumfordUpstream.ClosedProjectiveDeRhamColumn

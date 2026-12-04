import Mumford.CubicToricScheme

/-! The maximal polynomial charts form an actual affine cover of the
Newton scheme. Intersections in this cover are the canonical ray faces. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Topology

noncomputable section
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

theorem witnessNewtonFaceOpen_comp {S T : NewtonFace} (f : S ⟶ T) :
    newtonFaceScheme.map f ≫ witnessNewtonFaceOpen T = witnessNewtonFaceOpen S :=
  colimit.w newtonFaceScheme f

theorem witnessNewtonFaceOpen_inter (S T : NewtonFace) :
    Set.range (witnessNewtonFaceOpen (faceInter S T)) =
      Set.range (witnessNewtonFaceOpen S) ∩ Set.range (witnessNewtonFaceOpen T) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨⟨newtonFaceScheme.map (homOfLE (faceInter_le_left S T)) y,?_⟩,
      ⟨newtonFaceScheme.map (homOfLE (faceInter_le_right S T)) y,?_⟩⟩
    · rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp]
    · rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp]
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    obtain ⟨K,f,g,z,hz,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff newtonFaceScheme).mp (hp.trans hq.symm)
    let t : K ⟶ faceInter S T := homOfLE (Finset.subset_inter (leOfHom f) (leOfHom g))
    refine ⟨newtonFaceScheme.map t z,?_⟩
    rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp,← witnessNewtonFaceOpen_comp f,
      Scheme.Hom.comp_apply,hz,hp]

theorem witnessNewton_maximal_surjective (x : witnessNewtonScheme) :
    ∃ a : Fin 29, ∃ p, witnessNewtonFaceOpen (maximalFace a) p = x := by
  obtain ⟨S,p,hp⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective newtonFaceScheme x
  obtain ⟨a,ha⟩ := S.property
  refine ⟨a,newtonFaceScheme.map (homOfLE ha) p,?_⟩
  rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp]
  exact hp

def witnessNewtonMaximalCover : witnessNewtonScheme.OpenCover where
  I₀ := Fin 29
  X a := newtonFaceScheme.obj (maximalFace a)
  f a := witnessNewtonFaceOpen (maximalFace a)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,fun i => inferInstance⟩
    intro x
    obtain ⟨a,p,hp⟩ := witnessNewton_maximal_surjective x
    exact ⟨a,p,hp⟩

def witnessNewtonMaximalOpens (a : Fin 29) : witnessNewtonScheme.Opens :=
  (witnessNewtonFaceOpen (maximalFace a)).opensRange

theorem witnessNewtonMaximalOpens_cover : iSup witnessNewtonMaximalOpens = ⊤ :=
  witnessNewtonMaximalCover.iSup_opensRange

instance witnessNewtonFace_isAffine (S : NewtonFace) : IsAffine (newtonFaceScheme.obj S) := by
  change IsAffine (Spec (CommRingCat.of (NewtonFaceRing S)))
  infer_instance

theorem witnessNewtonMaximalOpens_affine (a : Fin 29) : IsAffineOpen (witnessNewtonMaximalOpens a) :=
  isAffineOpen_opensRange (witnessNewtonFaceOpen (maximalFace a))

theorem witnessNewtonMaximalOpens_inter (a b : Fin 29) :
    witnessNewtonMaximalOpens a ⊓ witnessNewtonMaximalOpens b =
      (witnessNewtonFaceOpen (faceInter (maximalFace a) (maximalFace b))).opensRange := by
  apply TopologicalSpace.Opens.ext
  exact (witnessNewtonFaceOpen_inter (maximalFace a) (maximalFace b)).symm

def positiveCharacterInRays (S : NewtonFace) : (Fin 5 →₀ ℕ) →+ rayCharacterMonoid S where
  toFun d := ⟨fun j => (d j : ℤ),fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩
  map_zero' := Subtype.ext rfl
  map_add' d e := Subtype.ext (funext fun _ => Int.natCast_add _ _)

def ambientRingToFace (S : NewtonFace) :
    MvPolynomial (Fin 5) ℂ →+* NewtonFaceRing S :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (positiveCharacterInRays S)

theorem ambientRingToFace_restrict {S T : NewtonFace} (h : S ≤ T) :
    (rayRingRestriction h).comp (ambientRingToFace T) = ambientRingToFace S := by
  unfold rayRingRestriction ambientRingToFace
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

def ambientNewtonSpace : Scheme := Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ))

def faceToAmbientNewtonSpace (S : NewtonFace) : newtonFaceScheme.obj S ⟶ ambientNewtonSpace :=
  Spec.map (CommRingCat.ofHom (ambientRingToFace S))

def witnessNewtonToAmbient : witnessNewtonScheme ⟶ ambientNewtonSpace :=
  colimit.desc newtonFaceScheme
    ⟨ambientNewtonSpace,fun S => faceToAmbientNewtonSpace S,by
      intro S T f
      change Spec.map (CommRingCat.ofHom (rayRingRestriction (leOfHom f))) ≫
        Spec.map (CommRingCat.ofHom (ambientRingToFace T)) =
          Spec.map (CommRingCat.ofHom (ambientRingToFace S)) ≫ 𝟙 _
      rw [Category.comp_id,← Spec.map_comp,← CommRingCat.ofHom_comp,ambientRingToFace_restrict]⟩

theorem witnessNewtonToAmbient_chart (S : NewtonFace) :
    witnessNewtonFaceOpen S ≫ witnessNewtonToAmbient = faceToAmbientNewtonSpace S :=
  colimit.ι_desc _ _

#print axioms witnessNewtonMaximalOpens_inter
#print axioms witnessNewtonToAmbient_chart

end
end Mumford.Cubic.Toric

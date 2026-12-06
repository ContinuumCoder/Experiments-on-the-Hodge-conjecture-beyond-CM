import MumfordUpstream.AffineNativeForms

/-! Local injectivity on coordinate forms detects genuine global sections of
the sheafified differential presheaf. -/

namespace MumfordUpstream.GenericFormFaithfulness

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.AffineNativeForms MumfordUpstream.NativeGlobalFormPullback
open MumfordUpstream.ProperAffineValuativeLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

abbrev rawFormPresheaf (X : Over complexBase) (n : ℤ) :=
  (Algebraic.Sheaves.deRhamPresheafComplexInt X).X n

abbrev formSheaf (X : Over complexBase) (n : ℤ) :=
  (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X).X n

def rawFormUnit (X : Over complexBase) (n : ℤ) :
    rawFormPresheaf X n ⟶ (formSheaf X n).obj :=
  toSheafify (Opens.grothendieckTopology X.left) (rawFormPresheaf X n)

def rawFormPullback {X Y : Over complexBase} (g : X ⟶ Y) (n : ℤ) :
    rawFormPresheaf Y n ⟶ (Opens.map g.left.base).op ⋙ rawFormPresheaf X n :=
  (OpenForms.presheafComplexPullbackInt g).f n

def sheafFormPullback {X Y : Over complexBase} (g : X ⟶ Y) (n : ℤ) :
    (formSheaf Y n).obj ⟶ (Opens.map g.left.base).op ⋙ (formSheaf X n).obj :=
  ((OpenForms.deRhamSheafDirectImageInt g).f n).hom

private theorem rawFormUnit_commutes {X Y : Over complexBase} (g : X ⟶ Y) (n : ℤ)
    (U : Y.left.Opens) :
    (rawFormUnit Y n).app (op U) ≫ (sheafFormPullback g n).app (op U) =
      (rawFormPullback g n).app (op U) ≫ (rawFormUnit X n).app (op (g.left ⁻¹ᵁ U)) :=
  congrArg (fun u => (u.f n).app (op U))
    (Algebraic.PullbackComposition.deRhamSheafDirectImageInt_unit g)

/-- A basis of opens with injective raw pullback detects the global forms
under pullback to a local affine spectrum. -/
theorem formSectionPullback_injective_of_rawBasis
    {B : Type} [CommRing B] [Algebra ℂ B] [IsLocalRing B] {Y : Over complexBase}
    (g : affineOver B ⟶ Y) (n : ℤ)
    (hb : ∀ (V : Y.left.Opens) (x : Y.left), x ∈ V →
      ∃ U : Y.left.Opens, U ≤ V ∧ x ∈ U ∧ g.left ⁻¹ᵁ U = ⊤ ∧
        Function.Injective ((rawFormPullback g n).app (op U))) :
    Function.Injective (formSectionPullback g n) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  let X := affineOver B
  let F := formSheaf Y n
  let G := formSheaf X n
  let η := rawFormUnit Y n
  let ηX := rawFormUnit X n
  let J := Opens.grothendieckTopology Y.left
  let q := rawFormPullback g n
  let p := sheafFormPullback g n
  let : Presheaf.IsLocallySurjective J η :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J (rawFormPresheaf Y n)))
  have hcover := Presheaf.imageSieve_mem J η a
  have hloc (x : Y.left) :
      ∃ U : Y.left.Opens, x ∈ U ∧ F.obj.map (homOfLE le_top : U ⟶ ⊤).op a = 0 := by
    obtain ⟨V,i,hi,hx⟩ := hcover x trivial
    obtain ⟨b,hbV⟩ := hi
    obtain ⟨U,hUV,hxU,hpre,hinj⟩ := hb V x hx
    let l : U ⟶ V := homOfLE hUV
    let bU := (rawFormPresheaf Y n).map l.op b
    have hbU : η.app (op U) bU = F.obj.map (homOfLE le_top : U ⟶ ⊤).op a := by
      have hn := NatTrans.naturality_apply η l.op b
      change η.app (op U) bU = F.obj.map l.op (η.app (op V) b) at hn
      rw [hn, hbV]
      exact ((F.obj).map_comp_apply i.op l.op a).symm
    have hup : p.app (op U) (η.app (op U) bU) = 0 := by
      rw [hbU, NatTrans.naturality_apply p (homOfLE le_top : U ⟶ ⊤).op]
      change ((Opens.map g.left.base).op ⋙ G.obj).map
        (homOfLE le_top : U ⟶ ⊤).op (formSectionPullback g n a) = 0
      rw [ha, map_zero]
    have hraw : ηX.app (op (g.left ⁻¹ᵁ U)) (q.app (op U) bU) = 0 :=
      (ConcreteCategory.congr_hom (rawFormUnit_commutes g n U) bU).symm.trans hup
    have hIso : IsIso (ηX.app (op (g.left ⁻¹ᵁ U))) := by
      rw [hpre]
      exact LocalSchemeSheafification.localSpec_sheafify_app_top_isIso B _
    have hInj := ((ConcreteCategory.isIso_iff_bijective _).mp hIso).1
    have hq : q.app (op U) bU = 0 := hInj (hraw.trans (map_zero _).symm)
    have hb0 : bU = 0 := hinj (hq.trans (map_zero _).symm)
    refine ⟨U,hxU,?_⟩
    rw [← hbU, hb0, map_zero]
  choose U hU hzero using hloc
  apply TopCat.Sheaf.eq_of_locally_eq' F U ⊤ (fun _ => homOfLE le_top)
  · intro x _
    exact Opens.mem_iSup.mpr ⟨x,hU x⟩
  · intro x
    exact (hzero x).trans (map_zero _).symm

#print axioms formSectionPullback_injective_of_rawBasis

end
end MumfordUpstream.GenericFormFaithfulness

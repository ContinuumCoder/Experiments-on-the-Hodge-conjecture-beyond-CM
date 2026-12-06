import MumfordUpstream.LocalHigherDirectImage
import OAI.AlgebraicGeometry.SheafCohomology.Cech.DerivedGlobalSections
import Mathlib.Topology.Sheaves.MayerVietoris

/-! Fixed-degree Zariski cohomology vanishing for a two-open cover. -/

namespace MumfordUpstream.ZariskiTwoOpenVanishing

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology.Cech

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}}
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf Ab X
private abbrev resH (F : Sh X) (U : Opens X) (n : ℕ) :=
  CategoryTheory.Sheaf.H ((TopCatRestrict.TopCat.Sheaf.restrict Ab U.isOpenEmbedding).obj F) n

private abbrev K (F : Sh X) := (injectiveResolution F).cocomplex
private abbrev sec (F : Sh X) (n : ℕ) (U : Opens X) := ((K F).X n).obj.obj (op U)
private abbrev d (F : Sh X) (n : ℕ) (U : Opens X) := ((K F).d n (n+1)).hom.app (op U)
private abbrev restrict {F : Sh X} {n : ℕ} {U V : Opens X} (h : V ≤ U) :=
  ((K F).X n).obj.map (homOfLE h).op

private theorem d_restrict (F : Sh X) (n : ℕ) {U V : Opens X} (h : V ≤ U) (a : sec F n U) :
    d F n V (restrict h a) = restrict h (d F n U a) :=
  ConcreteCategory.congr_hom (((K F).d n (n+1)).hom.naturality (homOfLE h).op) a

private theorem d_d (F : Sh X) (n : ℕ) (U : Opens X) (a : sec F n U) :
    d F (n+1) U (d F n U a) = 0 :=
  ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op U)) ((K F).d_comp_d n (n+1) (n+2))) a

private theorem sectionDegreeZero_eq_zero (F : Sh X) (W : Opens X)
    (hW : Subsingleton (resH F W 0)) (x : sec F 0 W) (hx : d F 0 W x = 0) : x = 0 := by
  let J := injectiveResolution F
  let S := ShortComplex.mk (J.ι.f 0) (J.cocomplex.d 0 1) J.ι_f_zero_comp_complex_d
  let R := TopCatRestrict.TopCat.Sheaf.restrict Ab W.isOpenEmbedding
  have hS : S.Exact := J.exact₀
  have hMono : Mono ((S.map R).f) := by
    change Mono (R.map (J.ι.f 0))
    infer_instance
  let e := CategoryTheory.Sheaf.H.equiv₀ (R.obj F) (isTerminalTop : IsTerminal (⊤ : Opens W))
  have hh : Subsingleton ((R.obj F).obj.obj (op ⊤)) :=
    ⟨fun a b => e.symm.injective (@Subsingleton.elim _ hW _ _)⟩
  have ht (z : (R.obj ((K F).X 0)).obj.obj (op ⊤))
      (hz : (R.map (J.cocomplex.d 0 1)).hom.app (op ⊤) z = 0) : z = 0 := by
    obtain ⟨y,hy⟩ := TopCat.Sheaf.sections_exact_of_left_exact (hS.map R) hMono z hz
    rw [@Subsingleton.elim _ hh y 0,map_zero] at hy
    exact hy.symm
  change ∀ (z : sec F 0 (W.isOpenEmbedding.functor.obj ⊤)),
    d F 0 (W.isOpenEmbedding.functor.obj ⊤) z = 0 → z = 0 at ht
  rw [Opens.isOpenEmbedding_obj_top W] at ht
  exact ht x hx

private theorem sectionPrimitive_glue (F : Sh X) (U V : Opens X) (n : ℕ)
    (hU : Subsingleton (resH F U (n+1))) (hV : Subsingleton (resH F V (n+1)))
    (hW : Subsingleton (resH F (U ⊓ V) n))
    (x : sec F (n+1) (U ⊔ V)) (hx : d F (n+1) (U ⊔ V) x = 0) :
    ∃ y : sec F n (U ⊔ V), d F n (U ⊔ V) y = x := by
  let W := U ⊓ V
  let lu : U ≤ U ⊔ V := le_sup_left
  let lv : V ≤ U ⊔ V := le_sup_right
  let iu : W ≤ U := inf_le_left
  let iv : W ≤ V := inf_le_right
  have hxU : d F (n+1) U (restrict lu x) = 0 := by rw [d_restrict,hx,map_zero]
  have hxV : d F (n+1) V (restrict lv x) = 0 := by rw [d_restrict,hx,map_zero]
  obtain ⟨a,ha⟩ := LocalHigherDirectImage.injectiveResolution_sections_exactAt F U n hU (restrict lu x) hxU
  obtain ⟨b,hb⟩ := LocalHigherDirectImage.injectiveResolution_sections_exactAt F V n hV (restrict lv x) hxV
  have hdiff : d F n W (restrict iu a - restrict iv b) = 0 := by
    rw [map_sub,d_restrict,d_restrict]
    change restrict iu (d F n U a) - restrict iv (d F n V b) = _
    rw [ha,hb,sub_eq_zero,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp]
    exact congrArg (fun f => ((K F).X (n+1)).obj.map f x) (Subsingleton.elim _ _)
  have hMatch : ∃ a' : sec F n U, d F n U a' = restrict lu x ∧ restrict iu a' = restrict iv b := by
    cases n with
    | zero =>
      refine ⟨a,ha,sub_eq_zero.mp ?_⟩
      exact sectionDegreeZero_eq_zero F W hW _ hdiff
    | succ n =>
      obtain ⟨z,hz⟩ := LocalHigherDirectImage.injectiveResolution_sections_exactAt F W n hW
        (restrict iu a - restrict iv b) hdiff
      let : ((K F).X n).IsFlasque :=
        @Compat.TopCat.Sheaf.IsFlasque.of_injective X ((K F).X n) ((injectiveResolution F).injective n)
      obtain ⟨w,hw⟩ := (AddCommGrpCat.epi_iff_surjective (restrict (F := F) (n := n) iu)).mp inferInstance z
      refine ⟨a - d F n U w,?_,?_⟩
      · rw [map_sub,d_d,sub_zero]
        exact ha
      · rw [map_sub,← d_restrict,hw,hz]
        abel
  obtain ⟨a',ha',hab⟩ := hMatch
  let S := Opens.mayerVietorisSquare U V
  let I := (sheafCompose (Opens.grothendieckTopology X) (forget Ab)).obj ((K F).X n)
  let J := (sheafCompose (Opens.grothendieckTopology X) (forget Ab)).obj ((K F).X (n+1))
  let g := S.sheafCondition_of_sheaf (F := I)
  let g' := S.sheafCondition_of_sheaf (F := J)
  let y : sec F n (U ⊔ V) := g.glue a' b hab
  have hyU : restrict lu y = a' := g.map_f₂₄_op_glue a' b hab
  have hyV : restrict lv y = b := g.map_f₃₄_op_glue a' b hab
  refine ⟨y,g'.ext ?_ ?_⟩
  · change restrict lu (d F n (U ⊔ V) y) = restrict lu x
    rw [← d_restrict,hyU]
    exact ha'
  · change restrict lv (d F n (U ⊔ V) y) = restrict lv x
    rw [← d_restrict,hyV]
    exact hb

/-- The cohomology in degree `n+1` vanishes if it vanishes on each
open in degree `n+1` and on their intersection in degree `n`. -/
theorem cohomology_succ_subsingleton_of_two_opens (F : Sh X) (U V : Opens X)
    (hcover : U ⊔ V = ⊤) (n : ℕ)
    (hU : Subsingleton (resH F U (n+1))) (hV : Subsingleton (resH F V (n+1)))
    (hW : Subsingleton (resH F (U ⊓ V) n)) :
    Subsingleton (CategoryTheory.Sheaf.H F (n+1)) := by
  let G := GlobalSectionsFunctor.TopCat.Sheaf.globalSectionsFunctor X
  let : G.Additive :=
    (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
  let V₀ := (sheafSections (Opens.grothendieckTopology X) Ab).obj (op (⊤ : Opens X))
  let C := (V₀.mapHomologicalComplex (.up ℕ)).obj (K F)
  let D := (G.mapHomologicalComplex (.up ℕ)).obj (K F)
  let e : G ≅ V₀ := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab isTerminalTop
  let eCD : D ≅ C := (NatIso.mapHomologicalComplex e (.up ℕ)).app (K F)
  have h : ∀ x : sec F (n+1) ⊤, d F (n+1) ⊤ x = 0 → ∃ y : sec F n ⊤, d F n ⊤ y = x := by
    rw [← hcover]
    exact sectionPrimitive_glue F U V n hU hV hW
  have hPrev : (ComplexShape.up ℕ).prev (n+1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  have hNext : (ComplexShape.up ℕ).next (n+1) = n+2 := (ComplexShape.up ℕ).next_eq' rfl
  have hC : C.ExactAt (n+1) := by
    apply (C.exactAt_iff' n (n+1) (n+2) hPrev hNext).2
    rw [ShortComplex.ab_exact_iff]
    exact h
  have hD : IsZero (D.homology (n+1)) :=
    hC.isZero_homology.of_iso ((HomologicalComplex.homologyFunctor Ab (.up ℕ) (n+1)).mapIso eCD)
  have hG := hD.of_iso ((injectiveResolution F).isoRightDerivedObj G (n+1))
  let eH := Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections F (n+1)
  have hs := AddCommGrpCat.isZero_iff_subsingleton.mp hG
  exact ⟨fun a b => eH.injective (@Subsingleton.elim _ hs _ _)⟩

#print axioms cohomology_succ_subsingleton_of_two_opens

end

end MumfordUpstream.ZariskiTwoOpenVanishing

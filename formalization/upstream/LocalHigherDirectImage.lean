import OAI.AlgebraicGeometry.SheafCohomology.Cech.InjectiveResolutionSections
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Topology.Sheaves.Abelian

/-! A fixed-degree higher direct image vanishes when cohomology in that
degree vanishes on an open basis of inverse images. The resolution
argument follows OpenAI's Čech comparison, with the acyclicity
assumption restricted to the one degree used in dimension shifting. -/

namespace MumfordUpstream.LocalHigherDirectImage

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open TopCat.Presheaf
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.SheafCohomology.Cech
open OAI.AlgebraicGeometry.SheafCohomology.Cech.AcyclicResolution.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
universe u

private abbrev AbSheaf (X : TopCat.{u}) := TopCat.Sheaf AddCommGrpCat.{u} X

section Resolution

variable {X : TopCat.{u}} (K : CochainComplex (AbSheaf X) ℕ)
variable {F : AbSheaf X} (e : F ⟶ K.X 0) (w : e ≫ K.d 0 1 = 0)
variable (haug : (ShortComplex.mk e (K.d 0 1) w).Exact)
variable (hpos : ∀ n, (resolutionDifferentialShortComplex K n).Exact)
variable (hK : ∀ p q, Subsingleton (CategoryTheory.Sheaf.H (K.X p) (q + 1)))

private abbrev initialCycleSequence : ShortComplex (AbSheaf X) :=
  let T := resolutionDifferentialShortComplex K 0
  ShortComplex.mk e T.toCycles (by
    rw [← cancel_mono T.iCycles, Category.assoc,T.toCycles_i,zero_comp]
    exact w)

include haug hpos in
private theorem initialCycleSequence_shortExact [Mono e] :
    (initialCycleSequence K e w).ShortExact := by
  let T := resolutionDifferentialShortComplex K 0
  let S := initialCycleSequence K e w
  have hKer : IsLimit (KernelFork.ofι S.f S.zero) :=
    isKernelOfComp T.iCycles T.f haug.fIsKernel S.zero T.toCycles_i
  have : Epi S.g := (hpos 0).epi_toCycles
  exact { exact := ShortComplex.exact_of_f_is_kernel S hKer }

include w haug hpos hK in
private theorem resolutionCycle_vanishing [Mono e] (n q : ℕ)
    (hF : Subsingleton (CategoryTheory.Sheaf.H F (q + n + 2))) :
    Subsingleton (CategoryTheory.Sheaf.H (resolutionDifferentialShortComplex K n).cycles (q + 1)) := by
  induction n generalizing q with
  | zero =>
    exact cohomology_right_vanish_of_shortExact
      (initialCycleSequence_shortExact K e w haug hpos) (q+1) (hK 0 q) (by simpa using hF)
  | succ n ih =>
    exact cohomology_right_vanish_of_shortExact
      (successiveResolutionCycleSequence_shortExact K hpos n) (q+1) (hK (n+1) q)
      (ih (q+1) (by simpa only [Nat.add_right_comm q 1 n,Nat.add_assoc] using hF))

include w haug hpos hK in
private theorem resolutionSections_exactAt [Mono e] (n : ℕ)
    (hF : Subsingleton (CategoryTheory.Sheaf.H F (n+1)))
    (x : (K.X (n+1)).obj.obj (op ⊤)) (hx : (K.d (n+1) (n+2)).hom.app (op ⊤) x = 0) :
    ∃ y : (K.X n).obj.obj (op ⊤), (K.d n (n+1)).hom.app (op ⊤) y = x := by
  let T := resolutionDifferentialShortComplex K n
  let S := ShortComplex.mk T.iCycles T.g T.iCycles_g
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S T.cyclesIsKernel
  obtain ⟨z,hz⟩ := TopCat.Sheaf.sections_exact_of_left_exact hS
    (inferInstance : Mono S.f) x hx
  have hsurj : Function.Surjective (T.toCycles.hom.app (op (⊤ : Opens X))) := by
    cases n with
    | zero =>
      letI := hF
      exact Exact.CategoryTheory.Sheaf.H.longSequence_surjective_of_subsingleton_H
        (initialCycleSequence_shortExact K e w haug hpos) isTerminalTop
    | succ n =>
      letI : Subsingleton (CategoryTheory.Sheaf.H
          (resolutionDifferentialShortComplex K n).cycles 1) :=
        resolutionCycle_vanishing K e w haug hpos hK n 0 (by simpa using hF)
      exact Exact.CategoryTheory.Sheaf.H.longSequence_surjective_of_subsingleton_H
        (successiveResolutionCycleSequence_shortExact K hpos n) isTerminalTop
  obtain ⟨y,hy⟩ := hsurj z
  refine ⟨y,?_⟩
  calc
    T.f.hom.app (op ⊤) y = (T.toCycles ≫ T.iCycles).hom.app (op ⊤) y := by rw [T.toCycles_i]
    _ = T.iCycles.hom.app (op ⊤) (T.toCycles.hom.app (op ⊤) y) := rfl
    _ = x := (congrArg _ hy).trans hz

end Resolution

theorem injectiveResolution_sections_exactAt {X : TopCat.{u}} (F : AbSheaf X) (V : Opens X) (n : ℕ)
    (hF : Subsingleton (CategoryTheory.Sheaf.H
      ((TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat V.isOpenEmbedding).obj F) (n+1)))
    (x : ((injectiveResolution F).cocomplex.X (n+1)).obj.obj (op V))
    (hx : ((injectiveResolution F).cocomplex.d (n+1) (n+2)).hom.app (op V) x = 0) :
    ∃ y : ((injectiveResolution F).cocomplex.X n).obj.obj (op V),
      ((injectiveResolution F).cocomplex.d n (n+1)).hom.app (op V) y = x := by
  let I := injectiveResolution F
  let R := TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat.{u} V.isOpenEmbedding
  let K := (R.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e : R.obj F ⟶ K.X 0 := R.map (I.ι.f 0)
  have w : e ≫ K.d 0 1 = 0 := by
    change R.map (I.ι.f 0) ≫ R.map (I.cocomplex.d 0 1) = 0
    rw [← R.map_comp,I.ι_f_zero_comp_complex_d,R.map_zero]
  have : Mono e := by dsimp [e]; infer_instance
  have haug : (ShortComplex.mk e (K.d 0 1) w).Exact := I.exact₀.map R
  have hpos (q : ℕ) : (resolutionDifferentialShortComplex K q).Exact := (I.exact_succ q).map R
  have hK (p q : ℕ) : Subsingleton (CategoryTheory.Sheaf.H (K.X p) (q+1)) := by
    have : TopCat.Sheaf.IsFlasque (I.cocomplex.X p) :=
      @Compat.TopCat.Sheaf.IsFlasque.of_injective X (I.cocomplex.X p) (I.injective p)
    have : TopCat.Sheaf.IsFlasque (K.X p) :=
      TopCatRestrict.TopCat.Sheaf.IsFlasque.of_restrict _ (I.cocomplex.X p) V.isOpenEmbedding
    exact Compat.TopCat.Sheaf.IsFlasque.subsingleton_H q
  have ht := resolutionSections_exactAt K e w haug hpos hK n hF
  change ∀ (x : (I.cocomplex.X (n+1)).obj.obj (op (V.isOpenEmbedding.functor.obj ⊤))),
    (I.cocomplex.d (n+1) (n+2)).hom.app (op (V.isOpenEmbedding.functor.obj ⊤)) x = 0 →
    ∃ y : (I.cocomplex.X n).obj.obj (op (V.isOpenEmbedding.functor.obj ⊤)),
      (I.cocomplex.d n (n+1)).hom.app (op (V.isOpenEmbedding.functor.obj ⊤)) y = x at ht
  rw [Opens.isOpenEmbedding_obj_top V] at ht
  exact ht x hx

theorem shortComplex_exact_of_basis {X : TopCat.{u}} (T : ShortComplex (AbSheaf X))
    {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (h : ∀ U ∈ B, Function.Exact (T.f.hom.app (op U)) (T.g.hom.app (op U))) :
    T.Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2
  intro p
  rw [ShortComplex.ab_exact_iff]
  intro z hz
  obtain ⟨U,hU,a,rfl⟩ := TopCat.Presheaf.exists_germ_eq T.X₂.obj z
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat p).map T.g.hom
    (TopCat.Presheaf.germ T.X₂.obj U p hU a) = 0 at hz
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
  let γ := ConcreteCategory.hom (TopCat.Presheaf.germ T.X₃.obj U p hU)
  change γ (T.g.hom.app (op U) a) = 0 at hz
  rw [← map_zero γ] at hz
  obtain ⟨V,hVp,hVB,hVU,_,hv⟩ := TopCat.Presheaf.germ_eq_of_isBasis hB T.X₃.obj p hU hU hz
  let v := T.X₂.obj.map (homOfLE hVU).op a
  have hv' : T.g.hom.app (op V) v = 0 := by
    rw [← ConcreteCategory.comp_apply, T.g.hom.naturality,ConcreteCategory.comp_apply]
    exact hv.trans (map_zero (ConcreteCategory.hom (T.X₃.obj.map _)))
  obtain ⟨b,hb⟩ := (h V hVB v).mp hv'
  refine ⟨TopCat.Presheaf.germ T.X₁.obj V p hVp b,?_⟩
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat p).map T.f.hom
    (TopCat.Presheaf.germ T.X₁.obj V p hVp b) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,hb]
  exact TopCat.Presheaf.germ_res_apply T.X₂.obj (homOfLE hVU) p hVp a

theorem higherDirectImage_isZero_of_basis {X Y : TopCat.{u}} (f : X ⟶ Y) (F : AbSheaf X)
    {B : Set (Opens Y)} (hB : Opens.IsBasis B) (n : ℕ)
    (h : ∀ U ∈ B, Subsingleton (CategoryTheory.Sheaf.H
      ((TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat ((Opens.map f).obj U).isOpenEmbedding).obj F)
      (n+1))) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).rightDerived (n+1)).obj F) := by
  let D := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  let I := injectiveResolution F
  let K := (D.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let T := resolutionDifferentialShortComplex K n
  have ht : T.Exact := by
    apply shortComplex_exact_of_basis T hB
    intro U hU x
    let V := (Opens.map f).obj U
    constructor
    · intro hx
      exact injectiveResolution_sections_exactAt F V n (h U hU) x hx
    · rintro ⟨y,rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun a => a.hom.app (op V))
        (I.cocomplex.d_comp_d n (n+1) (n+2))) y
  have hPrev : (ComplexShape.up ℕ).prev (n+1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  have hNext : (ComplexShape.up ℕ).next (n+1) = n+2 := (ComplexShape.up ℕ).next_eq' rfl
  have hExact : K.ExactAt (n+1) := (K.exactAt_iff' n (n+1) (n+2) hPrev hNext).2 ht
  exact hExact.isZero_homology.of_iso (I.isoRightDerivedObj D (n+1))

#print axioms higherDirectImage_isZero_of_basis

end
end MumfordUpstream.LocalHigherDirectImage

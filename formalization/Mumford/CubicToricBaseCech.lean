import Mumford.CubicToricBaseSections
import Mumford.CubicToricPrincipalCechExact

/-! The restriction from the full Newton cover to its preimage over a
base principal open localizes the actual coefficient Čech complex. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

abbrev NewtonOpenCochain (k : RayHeight.RayHeight)
    (U : Fin 29 → witnessNewtonScheme.Opens) (n : ℕ) :=
  ∀ f : Fin (n+1) → Fin 29, NewtonBaseSection k (cechIntersection U f)

def newtonOpenDelta (k : RayHeight.RayHeight)
    (U : Fin 29 → witnessNewtonScheme.Opens) (n : ℕ) :
    NewtonOpenCochain k U n →ₗ[NewtonAmbientRing] NewtonOpenCochain k U (n+1) :=
  LinearMap.pi fun f =>
    ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
      (newtonBaseSectionRestriction k (cechIntersection_le_precomp U f j.succAbove)).comp
        (LinearMap.proj (i := f ∘ j.succAbove))

theorem newtonOpenDelta_apply (k : RayHeight.RayHeight)
    (U : Fin 29 → witnessNewtonScheme.Opens) (n : ℕ) (x : NewtonOpenCochain k U n) :
    newtonOpenDelta k U n x = abelianCechDelta (RayHeight.coefficientPresheaf k) U n x := by
  funext f
  simp only [newtonOpenDelta,abelianCechDelta,LinearMap.pi_apply,LinearMap.sum_apply]
  rfl

theorem newtonCechIntersection_mono {U V : Fin 29 → witnessNewtonScheme.Opens}
    (h : ∀ i, U i ≤ V i) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection U f ≤ cechIntersection V f :=
  iInf_mono fun i => h (f i)

def newtonOpenCechRestriction (k : RayHeight.RayHeight)
    {U V : Fin 29 → witnessNewtonScheme.Opens} (h : ∀ i, U i ≤ V i) (n : ℕ) :
    NewtonOpenCochain k V n →ₗ[NewtonAmbientRing] NewtonOpenCochain k U n :=
  LinearMap.pi fun f =>
    (newtonBaseSectionRestriction k (newtonCechIntersection_mono h n f)).comp
      (LinearMap.proj (i := f))

theorem newtonOpenCechRestriction_commutes (k : RayHeight.RayHeight)
    {U V : Fin 29 → witnessNewtonScheme.Opens} (h : ∀ i, U i ≤ V i) (n : ℕ) :
    (newtonOpenDelta k U n).comp (newtonOpenCechRestriction k h n) =
      (newtonOpenCechRestriction k h (n+1)).comp (newtonOpenDelta k V n) := by
  apply LinearMap.ext
  intro x
  funext f
  simp only [LinearMap.comp_apply,newtonOpenCechRestriction,LinearMap.pi_apply,
    LinearMap.proj_apply,newtonOpenDelta_apply,abelianCechDelta]
  change ∑ j : Fin (n+2), _ = (newtonBaseSectionRestriction k
      (newtonCechIntersection_mono h (n+1) f)) (∑ j : Fin (n+2), _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  congr 1
  let F := RayHeight.coefficientPresheaf k
  change F.map _ (F.map _ _) = F.map _ (F.map _ _)
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← F.map_comp,← F.map_comp]
  congr 2

abbrev NewtonPrincipalOpen (r : NewtonAmbientRing) : witnessNewtonScheme.Opens :=
  witnessNewtonToAmbient ⁻¹ᵁ PrimeSpectrum.basicOpen r

abbrev newtonPrincipalCover (r : NewtonAmbientRing) : Fin 29 → witnessNewtonScheme.Opens :=
  fun a => witnessNewtonMaximalOpens a ⊓ NewtonPrincipalOpen r

abbrev newtonPrincipalCover_le (r : NewtonAmbientRing) (a : Fin 29) :
    newtonPrincipalCover r a ≤ witnessNewtonMaximalOpens a := inf_le_left

theorem newtonPrincipalCechIntersection (r : NewtonAmbientRing)
    (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection (newtonPrincipalCover r) f =
      (witnessNewtonFaceOpen (tupleFace n f)) ''ᵁ facePrincipalOpen (tupleFace n f) r := by
  rw [← facePrincipalOpen_preimage,Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← witnessNewtonTuples_opens]
  change (⨅ i, witnessNewtonMaximalOpens (f i) ⊓ NewtonPrincipalOpen r) =
    (⨅ i, witnessNewtonMaximalOpens (f i)) ⊓ NewtonPrincipalOpen r
  apply le_antisymm
  · exact le_inf (le_iInf fun i => (iInf_le _ i).trans inf_le_left)
      ((iInf_le _ 0).trans inf_le_right)
  · exact le_iInf fun i => inf_le_inf (iInf_le _ i) le_rfl

theorem newtonFullCechIntersection (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection witnessNewtonMaximalOpens f = (witnessNewtonFaceOpen (tupleFace n f)) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact witnessNewtonTuples_opens n f

def newtonBaseSectionCongr (k : RayHeight.RayHeight) {U V : witnessNewtonScheme.Opens}
    (h : U = V) : NewtonBaseSection k U ≃ₗ[NewtonAmbientRing] NewtonBaseSection k V :=
  h ▸ LinearEquiv.refl _ _

theorem newtonBaseSectionCongr_apply (k : RayHeight.RayHeight) {U V : witnessNewtonScheme.Opens}
    (h : U = V) (x : NewtonBaseSection k U) :
    newtonBaseSectionCongr k h x = (RayHeight.coefficientPresheaf k).map (eqToHom (congrArg op h)) x := by
  subst V
  simp [newtonBaseSectionCongr]

def fullCechFaceLinearIso (k : RayHeight.RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    FullCechFace k n f ≃ₗ[NewtonAmbientRing] NewtonBaseSection k (cechIntersection witnessNewtonMaximalOpens f) :=
  (faceImageSectionLinearIso k (tupleFace n f) ⊤).trans
    (newtonBaseSectionCongr k (newtonFullCechIntersection n f).symm)

def principalCechFaceLinearIso (k : RayHeight.RayHeight) (n : ℕ) (r : NewtonAmbientRing)
    (f : Fin (n+1) → Fin 29) :
    PrincipalCechFace k n r f ≃ₗ[NewtonAmbientRing]
      NewtonBaseSection k (cechIntersection (newtonPrincipalCover r) f) :=
  (faceImageSectionLinearIso k (tupleFace n f) (facePrincipalOpen (tupleFace n f) r)).trans
    (newtonBaseSectionCongr k (newtonPrincipalCechIntersection r n f).symm)

theorem newtonOpenCechRestriction_chart_commutes (k : RayHeight.RayHeight) (n : ℕ)
    (r : NewtonAmbientRing) (x : ∀ f, FullCechFace k n f) :
    newtonOpenCechRestriction k (newtonPrincipalCover_le r) n (fun f => fullCechFaceLinearIso k n f (x f)) =
      fun f => principalCechFaceLinearIso k n r f (principalNewtonCechRestriction k n r x f) := by
  funext f
  simp only [newtonOpenCechRestriction,principalNewtonCechRestriction,
    LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,fullCechFaceLinearIso,
    principalCechFaceLinearIso,LinearEquiv.trans_apply,newtonBaseSectionCongr_apply]
  let M := RayHeight.witnessToricCoefficientModule k
  let T := tupleFace n f
  let ι := witnessNewtonFaceOpen T
  let V := facePrincipalOpen T r
  have hn := Scheme.Modules.map_restrictAppIso_hom_apply M V.leTop.op (x f) (f := ι)
  rw [faceImageSectionLinearIso_apply,faceImageSectionLinearIso_apply]
  change M.presheaf.map _ (M.presheaf.map _ ((M.restrictAppIso ι ⊤).hom (x f))) =
    M.presheaf.map _ ((M.restrictAppIso ι V).hom ((M.restrict ι).presheaf.map V.leTop.op (x f)))
  rw [hn]
  let a := eqToHom (congrArg op (newtonFullCechIntersection n f).symm)
  let b := (homOfLE (newtonCechIntersection_mono (newtonPrincipalCover_le r) n f)).op
  let c := (homOfLE (Scheme.Hom.image_mono ι (leOfHom V.leTop))).op
  let d := eqToHom (congrArg op (newtonPrincipalCechIntersection r n f).symm)
  have he : M.presheaf.map a ≫ M.presheaf.map b = M.presheaf.map c ≫ M.presheaf.map d := by
    rw [← M.presheaf.map_comp,← M.presheaf.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom he ((M.restrictAppIso ι ⊤).hom (x f))

theorem newtonOpenCechRestriction_isLocalization (k : RayHeight.RayHeight) (n : ℕ)
    (r : NewtonAmbientRing) :
    IsLocalizedModule (Submonoid.powers r)
      (newtonOpenCechRestriction k (newtonPrincipalCover_le r) n) := by
  let g := principalNewtonCechRestriction k n r
  let g' := newtonOpenCechRestriction k (newtonPrincipalCover_le r) n
  let e := LinearEquiv.piCongrRight (fun f => fullCechFaceLinearIso k n f)
  let e' := LinearEquiv.piCongrRight (fun f => principalCechFaceLinearIso k n r f)
  have h : g'.comp e.toLinearMap = e'.toLinearMap.comp g := by
    apply LinearMap.ext
    intro x
    exact newtonOpenCechRestriction_chart_commutes k n r x
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers r) e.toLinearMap e.bijective).mp
  rw [h]
  exact (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers r) e'.toLinearMap e'.bijective).mpr
    (principalNewtonCechRestriction_isLocalization k n r)

theorem newtonOpenCech_principal_exact (k : RayHeight.RayHeight) (n : ℕ)
    (r : NewtonAmbientRing)
    (h : Function.Exact (newtonOpenDelta k witnessNewtonMaximalOpens n)
      (newtonOpenDelta k witnessNewtonMaximalOpens (n+1))) :
    Function.Exact (newtonOpenDelta k (newtonPrincipalCover r) n)
      (newtonOpenDelta k (newtonPrincipalCover r) (n+1)) := by
  let S := Submonoid.powers r
  let f (i : ℕ) := newtonOpenCechRestriction k (newtonPrincipalCover_le r) i
  letI (i : ℕ) : IsLocalizedModule S (f i) := newtonOpenCechRestriction_isLocalization k i r
  have hDelta (i : ℕ) :
      IsLocalizedModule.map S (f i) (f (i+1)) (newtonOpenDelta k witnessNewtonMaximalOpens i) =
        newtonOpenDelta k (newtonPrincipalCover r) i := by
    apply IsLocalizedModule.ext S (f i) (IsLocalizedModule.map_units (f (i+1)))
    rw [IsLocalizedModule.map_comp]
    exact (newtonOpenCechRestriction_commutes k (newtonPrincipalCover_le r) i).symm
  exact (hDelta n) ▸ (hDelta (n+1)) ▸ IsLocalizedModule.map_exact S (f n) (f (n+1)) (f (n+2)) _ _ h

theorem witnessZeroPole_principalNewtonCech_exact (k : Fin 6) (n : ℕ) (r : NewtonAmbientRing)
    (h : ∀ c : NativeNewtonCochain (zeroPoleHeight k) (n+1),
      abelianCechDelta _ _ (n+1) c = 0 → ∃ b : NativeNewtonCochain (zeroPoleHeight k) n,
        abelianCechDelta _ _ n b = c) :
    Function.Exact (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) n)
      (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) (n+1)) := by
  apply newtonOpenCech_principal_exact
  intro c
  rw [newtonOpenDelta_apply]
  constructor
  · intro hc
    obtain ⟨b,hb⟩ := h c hc
    refine ⟨b,?_⟩
    rw [newtonOpenDelta_apply]
    exact hb
  · rintro ⟨b,rfl⟩
    rw [newtonOpenDelta_apply]
    exact nativeNewtonDelta_square _ n b

theorem witnessZeroPole_principalNewtonCech_H1 (k : Fin 6) (r : NewtonAmbientRing) :
    Function.Exact (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) 0)
      (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) 1) :=
  witnessZeroPole_principalNewtonCech_exact k 0 r (zeroPole_nativeCech_H1_exact k)

theorem witnessZeroPole_principalNewtonCech_H2 (k : Fin 6) (r : NewtonAmbientRing) :
    Function.Exact (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) 1)
      (newtonOpenDelta (zeroPoleHeight k) (newtonPrincipalCover r) 2) :=
  witnessZeroPole_principalNewtonCech_exact k 1 r (zeroPole_nativeCech_H2_exact k)

#print axioms newtonOpenCechRestriction_chart_commutes
#print axioms witnessZeroPole_principalNewtonCech_H1
#print axioms witnessZeroPole_principalNewtonCech_H2

end
end Mumford.Cubic.Toric

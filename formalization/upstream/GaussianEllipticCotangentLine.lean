import MumfordUpstream.GaussianEllipticChartBasis
import MumfordUpstream.AffineExteriorLineBasis
import MumfordUpstream.AffineRankOneExteriorSections
import OAI.AlgebraicGeometry.SurfaceCones.AffineExteriorSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralGlobalSections

/-! The invariant differential trivializes the cotangent line of the
actual compact auxiliary elliptic curve. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Opposite Module
open MumfordUpstream.AffineExteriorLineBasis MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.ActualLineFrames
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open scoped KaehlerDifferential

noncomputable section

attribute [local instance] sectionAlgebra

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev S := compactOver .E₀
private abbrev X := compactCurve .E₀
private abbrev Y (i : Bool) := affineSchemeOver ℂ (ellipticChartRing i)
private abbrev f := ellipticChartInclusion
private abbrev A (i : Bool) := Affine.ExteriorRestrictions.globalCoordinateAlgebra (Y i)

private def affineSections (i : Bool) : ellipticChartRing i ≃ₐ[ℂ] A i :=
  (ellipticChartSectionsEquiv i).trans (Open.ExteriorPresheaf.openImageSectionAlgEquiv (f i) ⊤)

private def affineBasis (i : Bool) : Basis (Fin 1) (A i) Ω[A i⁄ℂ] :=
  (Basis.singleton (Fin 1) (A i)).map
    (kaehlerChartTransportRankOne (affineSections i) (ellipticChartDifferentialEquiv i))

private theorem affineBasis_apply (i : Bool) : affineBasis i 0 =
    kaehlerChartPullback (affineSections i).toAlgHom (ellipticChartDifferential i) := by
  rw [affineBasis,Basis.map_apply,Basis.singleton_apply,kaehlerChartTransportRankOne_apply,map_one,
    ellipticChartDifferentialEquiv_one]

theorem ellipticChart_nativeExterior_surjective (i : Bool) :
    Function.Surjective (nativeExteriorSection S 1 (ellipticChartOpen i)) := by
  let : IsAffine (Y i).left := inferInstanceAs (IsAffine (Spec (.of (ellipticChartRing i))))
  exact nativeExteriorSection_openAffine_rankOne_surjective (f i) (affineBasis i)

private def sectionRaw (i : Bool) :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf S 1).obj (op (ellipticChartOpen i)) :=
  exteriorPower.ιMulti ((sectionAlgebras ℂ S).obj (op (ellipticChartOpen i))) 1
    (fun _ => kaehlerChartPullback (ellipticChartSectionsEquiv i).toAlgHom (ellipticChartDifferential i))

private theorem chartPullback_raw (i : Bool) :
    Open.ExteriorPresheaf.exteriorOpenModuleMap (f i) 1 (op ⊤) (sectionRaw i) =
      exteriorPower.ιMulti (A i) 1 (fun _ => affineBasis i 0) := by
  let U := ellipticChartOpen i
  let A₀ := (sectionAlgebras ℂ S).obj (op U)
  let hAlg : A₀ →ₐ[ℂ] A i := Open.ExteriorPresheaf.openImageSectionAlgHom (f i) ⊤
  let hMap : A₀ ⟶ A i := ConcreteCategory.ofHom (C := CommAlgCat ℂ) hAlg
  let hChart := (ellipticChartSectionsEquiv i).toAlgHom
  let a := ellipticChartDifferential i
  change formsMap hMap 1 (exteriorPower.ιMulti A₀ 1 (fun _ => kaehlerChartPullback hChart a)) =
    exteriorPower.ιMulti (A i) 1 (fun _ => affineBasis i 0)
  rw [formsMap_mk,affineBasis_apply]
  have h : oneFormsMap hMap (kaehlerChartPullback hChart a) =
      kaehlerChartPullback (affineSections i).toAlgHom a := by
    change kaehlerChartPullback hAlg (kaehlerChartPullback hChart a) =
      kaehlerChartPullback (hAlg.comp hChart) a
    exact (kaehlerChartPullback_comp hChart hAlg a).symm
  exact congrArg (exteriorPower.ιMulti (A i) 1) (funext fun _ => h)

private theorem compactEllipticLocalForm_isFrame (i : Bool) :
    IsIso (overFromSection EllipticOneForms (ellipticChartOpen i) (compactEllipticLocalForm i)) := by
  let U := ellipticChartOpen i
  let T := Y i
  let g := f i
  let : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of (ellipticChartRing i))))
  let M := EllipticOneForms
  let G := Exterior.OpenSheaf.exteriorOpenSheafIso g 1
  obtain ⟨e,he⟩ := exists_affineExteriorLineIso T (affineBasis i)
  let u := G ≪≫ e.symm
  have h1 : G.hom.val.app (op ⊤) (chartFrame g.left u) =
      e.hom.val.app (op ⊤) (1 : Γ(T.left,⊤)) := by
    change G.hom.val.app (op ⊤)
      (G.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) (1 : Γ(T.left,⊤)))) = _
    exact ConcreteCategory.congr_hom
      (congrArg (fun a => a.val.app (op ⊤)) G.inv_hom_id) _
  have h2 : G.hom.val.app (op ⊤) (compactEllipticLocalForm i) =
      nativeExteriorSection T 1 ⊤ (exteriorPower.ιMulti (A i) 1 fun _ => affineBasis i 0) := by
    let ω := sectionRaw i
    have hl : nativeExteriorSection S 1 U ω = compactEllipticLocalForm i :=
      (compactEllipticLocalForm_eq i).symm
    rw [← hl]
    exact (nativeExteriorSection_openImmersion g 1 ⊤ ω).trans
      (congrArg (nativeExteriorSection T 1 ⊤) (chartPullback_raw i))
  let : IsIso (G.hom.val.app (op ⊤)) := by
    change IsIso ((PresheafOfModules.evaluation T.left.ringCatSheaf.obj (op ⊤)).map
      ((SheafOfModules.forget T.left.ringCatSheaf).map G.hom))
    infer_instance
  have hEq : chartFrame g.left u = compactEllipticLocalForm i :=
    (ConcreteCategory.bijective_of_isIso (G.hom.val.app (op ⊤))).injective
      (h1.trans (he.trans h2.symm))
  rw [← hEq]
  exact chartFrame_isIso g.left u

theorem compactEllipticFiniteLocalForm_ne_zero : compactEllipticLocalForm false ≠ 0 := by
  let U := ellipticChartOpen false
  let f := overFromSection EllipticOneForms U (compactEllipticLocalForm false)
  let W := op (Over.mk (𝟙 U))
  let : IsIso f := compactEllipticLocalForm_isFrame false
  let e := asIso f
  intro h
  have he := overFromSection_top EllipticOneForms U (compactEllipticLocalForm false)
  change f.val.app W (1 : Γ(X,U)) = compactEllipticLocalForm false at he
  let A₀ := (SheafOfModules.unit (X.ringCatSheaf.over U)).val.obj W
  let u : A₀ := (1 : Γ(X,U))
  have hback := ConcreteCategory.congr_hom
    (congrArg (fun g => g.val.app W) e.hom_inv_id) u
  change e.inv.val.app W (f.val.app W (1 : Γ(X,U))) = (1 : Γ(X,U)) at hback
  rw [he,h,map_zero] at hback
  have hx := congrArg (fun c : Γ(X,U) =>
    ellipticChartToField false ((ellipticChartSectionsEquiv false).symm c)) hback.symm
  exact one_ne_zero (by simpa only [map_one, map_zero] using hx)

private theorem oneForms_coversTop : (⨆ i, ellipticChartOpen i) = (⊤ : X.Opens) := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := ellipticChartOpen_covers x
  exact le_iSup ellipticChartOpen i hi

/-- The compact elliptic curve has trivial algebraic cotangent bundle. -/
theorem compactEllipticCotangentLine :
    Nonempty (SheafOfModules.unit X.ringCatSheaf ≅ EllipticOneForms) := by
  obtain ⟨s,hs⟩ := exists_compactEllipticInvariantDifferential
  let M := SheafOfModules.unit X.ringCatSheaf
  let N := EllipticOneForms
  let U := ellipticChartOpen
  let uM (i : Bool) : M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)) := Iso.refl _
  let uN (i : Bool) : N.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)) :=
    letI := compactEllipticLocalForm_isFrame i
    (asIso (overFromSection N (U i) (compactEllipticLocalForm i))).symm
  apply exists_iso_of_matching_frames M N U oneForms_coversTop uM uN
  intro i j V hi hj
  refine ⟨1,?_ ,?_⟩
  · change (1 : Γ(X,V)) = (1 : Γ(X,V)) • (1 : Γ(X,V))
    rw [one_smul]
  · rw [one_smul]
    have hRestrict (k : Bool) (hk : V ≤ U k) :
        frame (uN k) V hk = s.app V (1 : Γ(X,V)) := by
      let : IsIso (overFromSection N (U k) (compactEllipticLocalForm k)) :=
        compactEllipticLocalForm_isFrame k
      have h := OAI.ActualLineFrames.overFromSection_frame (compactEllipticLocalForm k) V hk
      have hNat := PresheafOfModules.naturality_apply s.val
        (homOfLE hk).op (1 : Γ(X,U k))
      rw [show s.val.app (op (U k)) (1 : Γ(X,U k)) = compactEllipticLocalForm k from hs k] at hNat
      have hone : (structureModule X).val.map (homOfLE hk).op (1 : Γ(X,U k)) = (1 : Γ(X,V)) :=
        map_one (X.presheaf.map (homOfLE hk).op).hom
      rw [hone] at hNat
      exact h.trans hNat.symm
    rw [hRestrict i hi,hRestrict j hj]

#print axioms compactEllipticCotangentLine
#print axioms compactEllipticFiniteLocalForm_ne_zero

end

end MumfordUpstream.GaussianAuxiliaryCurves

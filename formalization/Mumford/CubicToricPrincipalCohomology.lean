import Mumford.CubicToricBaseCech

/-! The positive-degree vanishings over every principal open of the
Newton base in the degrees needed for the top two forms. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

abbrev PrincipalNewtonScheme (r : NewtonAmbientRing) := (NewtonPrincipalOpen r).toScheme

abbrev principalNewtonRestrictedCover (r : NewtonAmbientRing) (a : Fin 29) :
    (PrincipalNewtonScheme r).Opens :=
  (NewtonPrincipalOpen r).ι ⁻¹ᵁ witnessNewtonMaximalOpens a

theorem principalNewtonRestrictedCover_top (r : NewtonAmbientRing) :
    ⨆ a, principalNewtonRestrictedCover r a = ⊤ :=
  (NewtonPrincipalOpen r).ι.iSup_preimage_eq_top witnessNewtonMaximalOpens_cover

theorem principalNewtonRestrictedCover_image (r : NewtonAmbientRing) (n : ℕ)
    (f : Fin (n+1) → Fin 29) :
    (NewtonPrincipalOpen r).ι ''ᵁ cechIntersection (principalNewtonRestrictedCover r) f =
      cechIntersection (newtonPrincipalCover r) f := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cechIntersection _ _ _).mpr fun i => ⟨(mem_cechIntersection _ _ _).mp hy i,y.property⟩
  · intro hx
    have h := (mem_cechIntersection _ _ _).mp hx
    let y : PrincipalNewtonScheme r := ⟨x,(h 0).2⟩
    exact ⟨y,(mem_cechIntersection _ _ _).mpr (fun i => (h i).1),rfl⟩

theorem principalNewtonRestrictedCover_tuples_affine (r : NewtonAmbientRing) (n : ℕ)
    (f : Fin (n+1) → Fin 29) :
    IsAffineOpen (∏ᶜ fun i : Fin (n+1) => principalNewtonRestrictedCover r (f i)) := by
  rw [Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  change IsAffineOpen (cechIntersection (principalNewtonRestrictedCover r) f)
  rw [← (NewtonPrincipalOpen r).ι.isAffineOpen_iff_of_isOpenImmersion,
    principalNewtonRestrictedCover_image, newtonPrincipalCechIntersection]
  exact IsAffineOpen.image_of_isOpenImmersion
    (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (NewtonFaceRing (tupleFace n f)))
      (ambientRingToFace (tupleFace n f) r)) _

abbrev principalNewtonHeightModule (k : RayHeight.RayHeight) (r : NewtonAmbientRing) :
    (PrincipalNewtonScheme r).Modules :=
  (RayHeight.witnessToricCoefficientModule k).restrict (NewtonPrincipalOpen r).ι

abbrev principalNewtonModule (k : Fin 6) (r : NewtonAmbientRing) :=
  principalNewtonHeightModule (zeroPoleHeight k) r

abbrev principalNewtonPresheaf (k : RayHeight.RayHeight) (r : NewtonAmbientRing) :=
  ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj
    (principalNewtonHeightModule k r)).obj

def principalNewtonCochainIso (k : RayHeight.RayHeight) (r : NewtonAmbientRing) (n : ℕ) :
    AbelianCechCochain (principalNewtonPresheaf k r) (principalNewtonRestrictedCover r) n ≃+
      NewtonOpenCochain k (newtonPrincipalCover r) n :=
  AddEquiv.piCongrRight fun f => by
    let F := RayHeight.coefficientPresheaf k
    let I := (RayHeight.witnessToricCoefficientModule k).restrictAppIso (NewtonPrincipalOpen r).ι
      (cechIntersection (principalNewtonRestrictedCover r) f)
    let E := F.mapIso (eqToIso (congrArg op (principalNewtonRestrictedCover_image r n f)))
    exact AddEquiv.ofBijective (ConcreteCategory.hom (I.hom ≫ E.hom))
      (ConcreteCategory.bijective_of_isIso (I.hom ≫ E.hom))

theorem principalNewtonCochainIso_delta (k : RayHeight.RayHeight) (r : NewtonAmbientRing) (n : ℕ)
    (c : AbelianCechCochain (principalNewtonPresheaf k r) (principalNewtonRestrictedCover r) n) :
    principalNewtonCochainIso k r (n+1) (abelianCechDelta _ _ n c) =
      newtonOpenDelta k (newtonPrincipalCover r) n (principalNewtonCochainIso k r n c) := by
  funext f
  rw [newtonOpenDelta_apply]
  simp only [abelianCechDelta,principalNewtonCochainIso,AddEquiv.piCongrRight_apply,
    AddEquiv.ofBijective_apply,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let M := RayHeight.witnessToricCoefficientModule k
  let F := RayHeight.coefficientPresheaf k
  let a := (homOfLE (cechIntersection_le_precomp (principalNewtonRestrictedCover r) f j.succAbove)).op
  let b := (homOfLE (cechIntersection_le_precomp (newtonPrincipalCover r) f j.succAbove)).op
  let ι := (NewtonPrincipalOpen r).ι
  let q := c (f ∘ j.succAbove)
  let U := cechIntersection (principalNewtonRestrictedCover r) (f ∘ j.succAbove)
  let V := cechIntersection (principalNewtonRestrictedCover r) f
  let eU := eqToHom (congrArg op (principalNewtonRestrictedCover_image r n (f ∘ j.succAbove)))
  let eV := eqToHom (congrArg op (principalNewtonRestrictedCover_image r (n+1) f))
  change F.map eV ((M.restrictAppIso ι V).hom ((M.restrict ι).presheaf.map a q)) =
    F.map b (F.map eU ((M.restrictAppIso ι U).hom q))
  rw [Scheme.Modules.map_restrictAppIso_hom_apply]
  let a' := (homOfLE (Scheme.Hom.image_mono ι (leOfHom a.unop))).op
  have he : F.map a' ≫ F.map eV = F.map eU ≫ F.map b := by
    rw [← F.map_comp,← F.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom he ((M.restrictAppIso ι U).hom q)

theorem witness_principalNewton_cohomology (k : RayHeight.RayHeight) (r : NewtonAmbientRing)
    (n : ℕ)
    (h : Function.Exact (newtonOpenDelta k (newtonPrincipalCover r) n)
      (newtonOpenDelta k (newtonPrincipalCover r) (n+1))) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (PrincipalNewtonScheme r)) (n+1)).obj
      ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj
        (principalNewtonHeightModule k r))) := by
  let U := principalNewtonRestrictedCover r
  let F := principalNewtonPresheaf k r
  let K := (cechComplexFunctor U).obj F
  have hPrev : (ComplexShape.up ℕ).prev (n+1) = n := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hNext : (ComplexShape.up ℕ).next (n+1) = (n+2) := (ComplexShape.up ℕ).next_eq' (by rfl)
  have hExact : K.ExactAt (n+1) := by
    rw [K.exactAt_iff' n (n+1) (n+2) hPrev hNext,ShortComplex.ab_exact_iff]
    intro x hx
    change K.d (n+1) (n+2) x = 0 at hx
    let e (j : ℕ) := (abelianCechCoordinates F U j).trans (principalNewtonCochainIso k r j)
    have hDelta (j : ℕ) (z : K.X j) :
        e (j+1) (K.d j (j+1) z) =
          newtonOpenDelta k (newtonPrincipalCover r) j (e j z) := by
      simp only [e,AddEquiv.trans_apply]
      have ha := abelianCechCoordinates_d F U j z
      exact (congrArg (principalNewtonCochainIso k r (j+1)) ha).trans
        (principalNewtonCochainIso_delta k r j _)
    have hX : newtonOpenDelta k (newtonPrincipalCover r) (n+1) (e (n+1) x) = 0 := by
      rw [← hDelta,hx,map_zero]
    obtain ⟨b,hb⟩ := (h (e (n+1) x)).mp hX
    refine ⟨(e n).symm b,?_⟩
    apply (e (n+1)).injective
    change e (n+1) (K.d n (n+1) ((e n).symm b)) = e (n+1) x
    rw [hDelta,AddEquiv.apply_symm_apply,hb]
  have hAcyclic : Cech.VerticalComparison.TopCat.Sheaf.CechIntersectionsAcyclic U
      ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj
        (principalNewtonHeightModule k r)) := by
    intro p i q
    change Subsingleton (AffineH.Projective.H
      ((Scheme.Modules.restrictFunctor (∏ᶜ fun j : Fin (p + 1) => (U (i j))).ι).obj
        (principalNewtonHeightModule k r)) (q + 1))
    have : IsAffine (∏ᶜ fun j : Fin (p+1) => (U (i j))).toScheme :=
      principalNewtonRestrictedCover_tuples_affine r p i
    exact AffineVanishing.Projective.moduleAffineHSucc_subsingleton _ q
  exact hExact.isZero_homology.of_iso
    (Cech.Comparison.TopCat.Sheaf.cechHomologySuccIsoOfAcyclicIntersections U _
      (principalNewtonRestrictedCover_top r) hAcyclic n).symm

theorem witnessZeroPole_principalNewton_H1_zero (k : Fin 6) (r : NewtonAmbientRing) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (PrincipalNewtonScheme r)) 1).obj
      ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj (principalNewtonModule k r))) :=
  witness_principalNewton_cohomology (zeroPoleHeight k) r 0 (witnessZeroPole_principalNewtonCech_H1 k r)

theorem witnessZeroPole_principalNewton_H2_zero (k : Fin 6) (r : NewtonAmbientRing) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (PrincipalNewtonScheme r)) 2).obj
      ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj (principalNewtonModule k r))) :=
  witness_principalNewton_cohomology (zeroPoleHeight k) r 1 (witnessZeroPole_principalNewtonCech_H2 k r)

#print axioms witnessZeroPole_principalNewton_H1_zero
#print axioms witnessZeroPole_principalNewton_H2_zero

end
end Mumford.Cubic.Toric

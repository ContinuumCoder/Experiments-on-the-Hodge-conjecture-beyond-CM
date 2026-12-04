import Mumford.DerivedSingleUnit

/-! # Hypercohomology of the two-term filtered de Rham complex

A differential from degree `n - 1` to degree `n` is the mapping cone of
the map between the two single complexes in degree `n`. The inclusion
of the last term computes hypercohomology in degree `n` when the preceding
term has vanishing derived sections in degrees zero and one.
-/

namespace Mumford.TwoTermHypercohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

abbrev single (A : C) (n : ℤ) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C n).obj A, ⟨n, inferInstance⟩⟩

private abbrev singleMap {A B : C} (f : A ⟶ B) (n : ℤ) : (single A n).obj ⟶ (single B n).obj :=
  (CochainComplex.singleFunctor C n).map f

/-- The complex with `A` in degree `n - 1`, `B` in degree `n`, and differential `f`. -/
def twoTerm {A B : C} (f : A ⟶ B) (n : ℤ) : CochainComplex.Plus C :=
  ⟨CochainComplex.mappingCone (singleMap f n),
    ⟨n - 1, CochainComplex.isStrictlyGE_mappingCone (singleMap f n) n n (n - 1)⟩⟩

/-- The inclusion of the degree `n` term into the two-term complex. -/
def lastTermInclusion {A B : C} (f : A ⟶ B) (n : ℤ) : single B n ⟶ twoTerm f n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage (CochainComplex.mappingCone.inr (singleMap f n))

private def triangle {A B : C} (f : A ⟶ B) (n : ℤ) : Triangle (DerivedCategory.Plus C) := by
  let Q := DerivedCategory.Plus.Q (C := C)
  let I := DerivedCategory.Plus.ι (C := C)
  let a : single A n ⟶ single B n := (CochainComplex.Plus.fullyFaithfulι C).preimage (singleMap f n)
  let b := lastTermInclusion f n
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (singleMap f n))
  exact Triangle.mk (Q.map a) (Q.map b)
    (I.preimage (T.mor₃ ≫ (I.commShiftIso (1 : ℤ)).inv.app (Q.obj (single A n))))

omit [EnoughInjectives C] in
set_option backward.isDefEq.respectTransparency false in
private theorem triangle_distinguished {A B : C} (f : A ⟶ B) (n : ℤ) :
    triangle f n ∈ distTriang (DerivedCategory.Plus C) := by
  let I := DerivedCategory.Plus.ι (C := C)
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (singleMap f n))
  change I.mapTriangle.obj (triangle f n) ∈ distTriang (DerivedCategory C)
  apply isomorphic_distinguished T (DerivedCategory.mappingCone_triangle_distinguished _) _
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp only [Iso.refl_hom]
    simp only [Category.comp_id, Category.id_comp]
    change DerivedCategory.Q.map
      ((CochainComplex.Plus.ι C).map ((CochainComplex.Plus.fullyFaithfulι C).preimage
        (X := single A n) (Y := single B n) (singleMap f n))) = _
    rw [Functor.FullyFaithful.map_preimage]
    rfl
  · dsimp only [Iso.refl_hom]
    simp only [Category.comp_id, Category.id_comp]
    change DerivedCategory.Q.map ((CochainComplex.Plus.ι C).map
      ((CochainComplex.Plus.fullyFaithfulι C).preimage (X := single B n) (Y := twoTerm f n)
        (CochainComplex.mappingCone.inr (singleMap f n)))) = _
    rw [Functor.FullyFaithful.map_preimage]
    rfl
  · dsimp only [Iso.refl_hom]
    simp only [Category.id_comp]
    let Q := DerivedCategory.Plus.Q (C := C)
    let e := (I.commShiftIso (1 : ℤ)).app ((DerivedCategory.Plus.Q (C := C)).obj (single A n))
    let S := shiftFunctor (DerivedCategory C) (1 : ℤ)
    let t : I.obj (Q.obj (twoTerm f n)) ⟶ S.obj (I.obj (Q.obj (single A n))) := T.mor₃
    let u : Q.obj (twoTerm f n) ⟶ (Q.obj (single A n))⟦(1 : ℤ)⟧ := I.preimage (t ≫ e.inv)
    change (I.map u ≫ e.hom) ≫ S.map (𝟙 (I.obj (Q.obj (single A n)))) = t
    calc
      _ = I.map u ≫ e.hom := by
        rw [S.map_id]
        exact Category.comp_id _
      _ = (t ≫ e.inv) ≫ e.hom :=
        congrArg (fun v => v ≫ e.hom) (I.map_preimage (t ≫ e.inv))
      _ = t := by
        rw [Category.assoc, e.inv_hom_id]
        exact Category.comp_id _

/-- Hypercohomology in the last degree comes from the last term if two
adjacent derived groups of the preceding term vanish. The isomorphism is
induced by the actual inclusion of the last term in the mapping cone. -/
def lastTermIso (F : C ⥤ D) [F.Additive] {A B : C} (f : A ⟶ B) (n : ℤ)
    (h₀ : IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n)))))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))))) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single B n))) ≅
    (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (twoTerm f n))) := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj (triangle f n)
  have hT : T ∈ distTriang (DerivedCategory.Plus D) :=
    F.rightDerivedFunctorPlus.map_distinguished _ (triangle_distinguished f n)
  have hm : Mono ((H.shift n).map T.mor₂) := by
    apply (H.homologySequence_mono_shift_map_mor₂_iff T hT n).mpr
    exact h₀.eq_of_src _ _
  have he : Epi ((H.shift n).map T.mor₂) := by
    apply (H.homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).mpr
    exact h₁.eq_of_tgt _ _
  have hi : IsIso ((H.shift n).map T.mor₂) := @isIso_of_mono_of_epi _ _ _ _ _ _ hm he
  exact @asIso _ _ _ _ ((H.shift n).map T.mor₂) hi

private def derivedSingleLowestIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (A : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))) ≅
        F.obj A := (Mumford.DerivedSingleUnit.singleLowestSectionsIso F A n).symm

/-- A section of the last term always determines a hypercohomology class. -/
def lastTermGlobalSectionsMap (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (n : ℤ) :
    F.obj B ⟶ (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (twoTerm f n))) :=
  (derivedSingleLowestIso F B n).inv ≫ (DerivedCategory.Plus.homologyFunctor D n).map
    (F.rightDerivedFunctorPlus.map (triangle f n).mor₂)

theorem lastTermGlobalSectionsMap_unit_factorization (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (n : ℤ) :
    lastTermGlobalSectionsMap F f n = (Mumford.DerivedSingleUnit.singleLowestSectionsIso F B n).hom ≫
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.Q (C := C)).map (lastTermInclusion f n))) := rfl

/-- Vanishing of the first derived functor on the preceding term
already gives representatives in the last term. Its space of global
sections controls only the ambiguity of those representatives. -/
theorem lastTermGlobalSectionsMap_epi (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (n : ℤ)
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))))) :
    Epi (lastTermGlobalSectionsMap F f n) := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj (triangle f n)
  have hT : T ∈ distTriang (DerivedCategory.Plus D) :=
    F.rightDerivedFunctorPlus.map_distinguished _ (triangle_distinguished f n)
  have he : Epi ((H.shift n).map T.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).mpr
      (h₁.eq_of_tgt _ _)
  change Epi ((derivedSingleLowestIso F B n).inv ≫ (H.shift n).map T.mor₂)
  exact @epi_comp D _ _ _ _ (derivedSingleLowestIso F B n).inv
    (by infer_instance) ((H.shift n).map T.mor₂) he

/-- In degree (n+1), a two-term complex in degrees (n-1,n) has
zero hypercohomology if the last term has zero first cohomology and
the preceding term has zero second cohomology. -/
theorem twoTerm_next_isZero (F : C ⥤ D) [F.Additive]
    {A B : C} (f : A ⟶ B) (n : ℤ)
    (hB : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single B n)))))
    (hA : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 2)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (twoTerm f n)))) := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj (triangle f n)
  have hT : T ∈ distTriang (DerivedCategory.Plus D) :=
    F.rightDerivedFunctorPlus.map_distinguished _ (triangle_distinguished f n)
  exact (H.homologySequence_exact₃ T hT (n + 1) (n + 2) (by omega)).isZero_X₂
    (hB.eq_of_src _ _) (hA.eq_of_tgt _ _)

/-- With a left exact functor, vanishing in degrees zero and one on the
preceding term identifies the top hypercohomology with the underived
functor on the last term. -/
def lastTermGlobalSectionsIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (n : ℤ) (h₀ : IsZero (F.obj A))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))))) :
    F.obj B ≅ (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (twoTerm f n))) :=
  (derivedSingleLowestIso F B n).symm ≪≫ lastTermIso F f n
    (h₀.of_iso (derivedSingleLowestIso F A n)) h₁

theorem lastTermGlobalSectionsIso_hom (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (n : ℤ) (h₀ : IsZero (F.obj A))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj (single A n))))) :
    (lastTermGlobalSectionsIso F f n h₀ h₁).hom = lastTermGlobalSectionsMap F f n := rfl

#print axioms lastTermIso
#print axioms lastTermGlobalSectionsIso
#print axioms lastTermGlobalSectionsIso_hom
#print axioms lastTermGlobalSectionsMap_unit_factorization
#print axioms lastTermGlobalSectionsMap_epi
#print axioms twoTerm_next_isZero

end

end Mumford.TwoTermHypercohomology

import OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.StalkQuasiIso
import Mathlib.Topology.Sheaves.AddCommGrpCat

/-! The differential of a sheaf complex restricts to termwise subsheaves
when it preserves their sections at every stalk. -/

namespace MumfordUpstream.SheafStalkwiseSubcomplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev C := AddCommGrpCat.{0}
private abbrev P (X : TopCat.{0}) := X.Sheaf C
private abbrev S (X : TopCat.{0}) (x : X) : P X ⥤ C :=
  TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x

/-- Equality of linear sheaf arrows is detected on the actual stalk arrows. -/
theorem sheafModuleMap_ext_stalks {X : TopCat.{0}} {A B : P X} {f g : A ⟶ B}
    (h : ∀ x, (S X x).map f = (S X x).map g) : f = g := by
  apply (TopCat.Sheaf.forget C X).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.section_ext B U.unop
  intro x hx
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx f.hom s).symm.trans
    ((ConcreteCategory.congr_hom (h x) (A.presheaf.germ U.unop x hx s)).trans
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx g.hom s))

private theorem cokernel_zero_of_stalkwise_factor {X : TopCat.{0}} {A B L : P X}
    (f : A ⟶ B) (m : L ⟶ B)
    (h : ∀ x, ∀ a : (S X x).obj A, ∃ l : (S X x).obj L,
      (S X x).map m l = (S X x).map f a) : f ≫ cokernel.π m = 0 := by
  apply sheafModuleMap_ext_stalks
  intro x
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨l,hl⟩ := h x a
  have hzero : (S X x).map m ≫ (S X x).map (cokernel.π m) = 0 := by
    rw [← Functor.map_comp,cokernel.condition,Functor.map_zero]
  rw [Functor.map_comp,Functor.map_zero]
  change (S X x).map (cokernel.π m) ((S X x).map f a) = 0
  rw [← hl]
  exact ConcreteCategory.congr_hom hzero l

/-- An arrow into a linear sheaf factors through a subsheaf if the
factorization exists on elements of every stalk. -/
def sheafModuleMap_factor_stalkwise {X : TopCat.{0}} {A B L : P X}
    (f : A ⟶ B) (m : L ⟶ B) [Mono m]
    (h : ∀ x, ∀ a : (S X x).obj A, ∃ l : (S X x).obj L,
      (S X x).map m l = (S X x).map f a) : A ⟶ L :=
  Abelian.monoLift m f (cokernel_zero_of_stalkwise_factor f m h)

@[reassoc]
theorem sheafModuleMap_factor_stalkwise_comp {X : TopCat.{0}} {A B L : P X}
    (f : A ⟶ B) (m : L ⟶ B) [Mono m]
    (h : ∀ x, ∀ a : (S X x).obj A, ∃ l : (S X x).obj L,
      (S X x).map m l = (S X x).map f a) :
    sheafModuleMap_factor_stalkwise f m h ≫ m = f :=
  Abelian.monoLift_comp _ _ _

variable {X : TopCat.{0}} (K : CochainComplex (P X) ℕ) (L : ℕ → P X)
  (m : ∀ n, L n ⟶ K.X n) [∀ n, Mono (m n)]
  (h : ∀ (n : ℕ) (x : X) (a : (S X x).obj (L n)),
    ∃ b : (S X x).obj (L (n+1)),
      (S X x).map (m (n+1)) b = (S X x).map (m n ≫ K.d n (n+1)) a)

private def subD (n : ℕ) : L n ⟶ L (n+1) :=
  sheafModuleMap_factor_stalkwise (m n ≫ K.d n (n+1)) (m (n+1)) (h n)

private theorem subD_comp (n : ℕ) : subD K L m h n ≫ m (n+1) = m n ≫ K.d n (n+1) :=
  sheafModuleMap_factor_stalkwise_comp _ _ _

/-- The literal term sheaves with the unique restricted differential. -/
def restrictedCochainComplex : CochainComplex (P X) ℕ :=
  CochainComplex.of L (subD K L m h) (fun n => by
    apply (cancel_mono (m (n+2))).mp
    rw [Category.assoc,subD_comp,← Category.assoc,subD_comp,Category.assoc,
      K.d_comp_d,comp_zero,zero_comp])

/-- The actual inclusion into the ambient cochain complex. -/
def restrictedCochainComplexInclusion : restrictedCochainComplex K L m h ⟶ K :=
  CochainComplex.ofHom m (fun n => by
    change m n ≫ K.d n (n+1) = (restrictedCochainComplex K L m h).d n (n+1) ≫ m (n+1)
    have hd : (restrictedCochainComplex K L m h).d n (n+1) = subD K L m h n :=
      CochainComplex.of_d L (subD K L m h) n
    rw [hd]
    exact (subD_comp K L m h n).symm)

/-- A comparison into the actual termwise subsheaves is a cochain map
once its composite with the native ordinary realization commutes with d. -/
def mapToRestrictedCochainComplex (T : CochainComplex (P X) ℕ)
    (f : ∀ n, T.X n ⟶ L n)
    (hf : ∀ n, T.d n (n+1) ≫ f (n+1) ≫ m (n+1) = f n ≫ m n ≫ K.d n (n+1)) :
    T ⟶ restrictedCochainComplex K L m h :=
  CochainComplex.ofHom f (fun n => by
    change f n ≫ (restrictedCochainComplex K L m h).d n (n+1) = T.d n (n+1) ≫ f (n+1)
    have hd : (restrictedCochainComplex K L m h).d n (n+1) = subD K L m h n :=
      CochainComplex.of_d L (subD K L m h) n
    rw [hd]
    apply (cancel_mono (m (n+1))).mp
    rw [Category.assoc,subD_comp,Category.assoc,hf])

#print axioms sheafModuleMap_factor_stalkwise_comp
#print axioms restrictedCochainComplexInclusion
#print axioms mapToRestrictedCochainComplex

end
end MumfordUpstream.SheafStalkwiseSubcomplex

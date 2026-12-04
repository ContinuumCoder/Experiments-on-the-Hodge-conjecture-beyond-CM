import Mumford.CubicToricPrincipalSections

/-! For each Čech degree the finite product of actual face sections
localizes at the same original base function. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem isLocalizedModule_finitePi {R ι : Type*} [CommSemiring R] [Fintype ι]
    (S : Submonoid R) {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i)
    [∀ i, IsLocalizedModule S (f i)] :
    IsLocalizedModule S (LinearMap.pi fun i => (f i).comp (LinearMap.proj (i := i))) := by
  classical
  constructor
  · intro s
    rw [Module.End.isUnit_iff]
    constructor
    · intro a b h
      funext i
      exact ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (f i) s)).1 (congrFun h i)
    · intro a
      have h (i : ι) : ∃ b : N i, (algebraMap R (Module.End R (N i)) s) b = a i :=
        ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (f i) s)).2 (a i)
      choose b hb using h
      exact ⟨b,funext hb⟩
  · intro y
    have h (i : ι) := IsLocalizedModule.surj S (f i) (y i)
    choose z hz using h
    let s (i : ι) : S := (z i).2
    let a (i : ι) : S := ∏ j ∈ Finset.univ.erase i, s j
    let b : S := ∏ i, s i
    have ha (i : ι) : a i * s i = b :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    refine ⟨⟨fun i => (a i : R) • (z i).1,b⟩,?_⟩
    funext i
    change (b : R) • y i = f i ((a i : R) • (z i).1)
    rw [← ha,Submonoid.coe_mul,mul_smul,map_smul]
    exact congrArg (fun x : N i => (a i : R) • x) (hz i)
  · intro x y hxy
    have h (i : ι) : ∃ s : S, s • x i = s • y i :=
      IsLocalizedModule.exists_of_eq (f := f i) (congrFun hxy i)
    choose s hs using h
    let a (i : ι) : S := ∏ j ∈ Finset.univ.erase i, s j
    let b : S := ∏ i, s i
    have ha (i : ι) : a i * s i = b :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    refine ⟨b,?_⟩
    funext i
    change (b : R) • x i = (b : R) • y i
    rw [← ha,Submonoid.coe_mul,mul_smul,mul_smul]
    exact congrArg (fun z : M i => (a i : R) • z) (hs i)

abbrev PrincipalCechFace (k : RayHeight.RayHeight) (n : ℕ) (r : NewtonAmbientRing)
    (f : Fin (n+1) → Fin 29) :=
  (witnessFaceCoefficientSectionPresheaf k (tupleFace n f)).obj (op (facePrincipalOpen (tupleFace n f) r))

abbrev FullCechFace (k : RayHeight.RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29) :=
  (witnessFaceCoefficientSectionPresheaf k (tupleFace n f)).obj (op ⊤)

def principalNewtonCechRestriction (k : RayHeight.RayHeight) (n : ℕ) (r : NewtonAmbientRing) :
    (∀ f, FullCechFace k n f) →ₗ[NewtonAmbientRing] (∀ f, PrincipalCechFace k n r f) :=
  LinearMap.pi fun f => (((witnessFaceCoefficientSectionPresheaf k (tupleFace n f)).map
    (facePrincipalOpen (tupleFace n f) r).leTop.op).hom).comp (LinearMap.proj (i := f))

theorem principalNewtonCechRestriction_isLocalization (k : RayHeight.RayHeight) (n : ℕ)
    (r : NewtonAmbientRing) :
    IsLocalizedModule (Submonoid.powers r) (principalNewtonCechRestriction k n r) := by
  let g (f : Fin (n+1) → Fin 29) : FullCechFace k n f →ₗ[NewtonAmbientRing] PrincipalCechFace k n r f :=
    ((witnessFaceCoefficientSectionPresheaf k (tupleFace n f)).map (facePrincipalOpen (tupleFace n f) r).leTop.op).hom
  letI (f : Fin (n+1) → Fin 29) : IsLocalizedModule (Submonoid.powers r) (g f) :=
    witnessFaceCoefficient_principalLocalization k (tupleFace n f) r
  exact isLocalizedModule_finitePi (Submonoid.powers r) g

#print axioms isLocalizedModule_finitePi
#print axioms principalNewtonCechRestriction_isLocalization

end
end Mumford.Cubic.Toric

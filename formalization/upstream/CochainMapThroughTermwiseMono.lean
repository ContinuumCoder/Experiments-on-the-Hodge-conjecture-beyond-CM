import MumfordUpstream.TwoTermResidueSequence

/-! Compatible factorizations through a termwise monomorphism assemble
to a cochain map with the prescribed composite. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C ι : Type*} [Category C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {R S K : HomologicalComplex C c} (m : S ⟶ K) (g : R ⟶ K)
  [∀ n, Mono (m.f n)]
  (f : ∀ n, R.X n ⟶ S.X n) (hf : ∀ n, f n ≫ m.f n = g.f n)

def cochainMapThroughTermwiseMono : R ⟶ S where
  f := f
  comm' i j _ := by
    apply (cancel_mono (m.f j)).mp
    rw [Category.assoc,← m.comm i j,← Category.assoc,hf i,g.comm i j,Category.assoc,hf j]

theorem cochainMapThroughTermwiseMono_comp : cochainMapThroughTermwiseMono m g f hf ≫ m = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact hf i

section TwoTerm

open Mumford.TwoTermHypercohomology MumfordUpstream.TwoTermResidueSequence

variable {A : Type*} [Category A] [Abelian A] {M N : A} (d : M ⟶ N) (n : ℤ)
  {S' K' : CochainComplex A ℤ} (i : S' ⟶ K') [∀ k, Mono (i.f k)]
  (c₀ : (twoTerm d n).obj ⟶ K')
  (a : (twoTerm d n).obj.X (n-1) ⟶ S'.X (n-1)) (b : (twoTerm d n).obj.X n ⟶ S'.X n)
  (ha : a ≫ i.f (n-1) = c₀.f (n-1)) (hb : b ≫ i.f n = c₀.f n)

private def liftTwoTermComponent (k : ℤ) : (twoTerm d n).obj.X k ⟶ S'.X k :=
  if h : k = n-1 then eqToHom (congrArg (twoTerm d n).obj.X h) ≫ a ≫ eqToHom (congrArg S'.X h.symm)
  else if h : k = n then eqToHom (congrArg (twoTerm d n).obj.X h) ≫ b ≫ eqToHom (congrArg S'.X h.symm)
  else 0

include ha hb in
private theorem liftTwoTermComponent_comp (k : ℤ) :
    liftTwoTermComponent d n a b k ≫ i.f k = c₀.f k := by
  by_cases h : k = n-1
  · subst k
    simpa [liftTwoTermComponent] using ha
  · by_cases h' : k = n
    · subst k
      simpa [liftTwoTermComponent,h] using hb
    · have hn : (ComplexShape.up ℤ).Rel (n-1) n := by change n-1+1=n; omega
      have hZ : IsZero ((twoTerm d n).obj.X k) :=
        (isZero_double_X d hn k h h').of_iso
          ((HomologicalComplex.eval A (.up ℤ) k).mapIso (twoTermDoubleIso d n).symm)
      exact hZ.eq_of_src _ _

def twoTermCochainMapThroughTermwiseMono : (twoTerm d n).obj ⟶ S' :=
  cochainMapThroughTermwiseMono i c₀ (liftTwoTermComponent d n a b)
    (liftTwoTermComponent_comp d n i c₀ a b ha hb)

theorem twoTermCochainMapThroughTermwiseMono_comp :
    twoTermCochainMapThroughTermwiseMono d n i c₀ a b ha hb ≫ i = c₀ :=
  cochainMapThroughTermwiseMono_comp ..

end TwoTerm

section PresentedTwoTerm

open Mumford.TwoTermHypercohomology

variable {A : Type*} [Category A] [Abelian A] {M N : A} (d : M ⟶ N) (n : ℤ)
  {R' S' K' : CochainComplex A ℤ} (hR : R' = (twoTerm d n).obj)
  (i : S' ⟶ K') [∀ k, Mono (i.f k)] (c : R' ⟶ K')
  (a : R'.X (n-1) ⟶ S'.X (n-1)) (b : R'.X n ⟶ S'.X n)
  (ha : a ≫ i.f (n-1) = c.f (n-1)) (hb : b ≫ i.f n = c.f n)

def presentedTwoTermCochainMapThroughMono : R' ⟶ S' := by
  subst R'
  exact twoTermCochainMapThroughTermwiseMono d n i c a b ha hb

theorem presentedTwoTermCochainMapThroughMono_comp :
    presentedTwoTermCochainMapThroughMono d n hR i c a b ha hb ≫ i = c := by
  subst R'
  exact twoTermCochainMapThroughTermwiseMono_comp d n i c a b ha hb

theorem presentedTwoTermCochainMapThroughMono_f_previous :
    (presentedTwoTermCochainMapThroughMono d n hR i c a b ha hb).f (n-1) = a := by
  subst R'
  change liftTwoTermComponent d n a b (n-1) = a
  simp [liftTwoTermComponent]

theorem presentedTwoTermCochainMapThroughMono_f_last :
    (presentedTwoTermCochainMapThroughMono d n hR i c a b ha hb).f n = b := by
  subst R'
  change liftTwoTermComponent d n a b n = b
  have h : n ≠ n - 1 := by omega
  simp [liftTwoTermComponent,h]

include hR in
theorem presentedTwoTerm_hom_ext {L : CochainComplex A ℤ} {u v : R' ⟶ L}
    (h₁ : u.f (n-1) = v.f (n-1)) (h₂ : u.f n = v.f n) : u = v := by
  subst R'
  exact MumfordUpstream.TwoTermResidueSequence.twoTermHom_ext d h₁ h₂

end PresentedTwoTerm

#print axioms cochainMapThroughTermwiseMono_comp
#print axioms twoTermCochainMapThroughTermwiseMono_comp
#print axioms presentedTwoTermCochainMapThroughMono_comp
#print axioms presentedTwoTermCochainMapThroughMono_f_previous
#print axioms presentedTwoTermCochainMapThroughMono_f_last
#print axioms presentedTwoTerm_hom_ext

end

end MumfordUpstream

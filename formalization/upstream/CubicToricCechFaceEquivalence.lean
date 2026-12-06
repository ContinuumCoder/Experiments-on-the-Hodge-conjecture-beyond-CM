import Mumford.CubicToricRayHeightSections

/-! An additive natural equivalence on the actual Newton faces
induces an equivalence of the ordinary affine Čech cochains. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev X := witnessNewtonScheme
private abbrev P := TopCat.Presheaf AddCommGrpCat X.toTopCat
private abbrev U := witnessNewtonMaximalOpens

private theorem cechTuple_eq_face (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection U f = openFace (tupleFace n f) :=
  witnessNewtonTuples_opens n f

private def tupleTransport (F : P) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    F.obj (op (cechIntersection U f)) ≃+ F.obj (op (openFace (tupleFace n f))) :=
  (F.mapIso (eqToIso (congrArg op (cechTuple_eq_face n f)))).addCommGroupIsoToAddEquiv

private theorem tupleTransport_face (F : P) (n : ℕ) (f : Fin (n+2) → Fin 29) (j : Fin (n+2))
    (x : F.obj (op (cechIntersection U (f ∘ j.succAbove)))) :
    tupleTransport F (n+1) f
      (F.map (homOfLE (cechIntersection_le_precomp U f j.succAbove)).op x) =
    F.map (homOfLE (openFace_le (tupleFace_delete_le n f j))).op
      (tupleTransport F n (f ∘ j.succAbove) x) := by
  let γ := eqToHom (congrArg op (cechTuple_eq_face n (f ∘ j.succAbove)))
  let δ := eqToHom (congrArg op (cechTuple_eq_face (n+1) f))
  let α := (homOfLE (cechIntersection_le_precomp U f j.succAbove)).op
  let β := (homOfLE (openFace_le (tupleFace_delete_le n f j))).op
  have he : F.map α ≫ F.map δ = F.map γ ≫ F.map β := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (F.map) (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom he x

/-- Degreewise comparison on the actual intersections of the entire
Newton cover. -/
def newtonFaceCechAddEquiv (F G : P)
    (e : ∀ S : NewtonFace, F.obj (op (openFace S)) ≃+ G.obj (op (openFace S))) (n : ℕ) :
    AbelianCechCochain F U n ≃+ AbelianCechCochain G U n :=
  AddEquiv.piCongrRight fun f =>
    (tupleTransport F n f).trans ((e (tupleFace n f)).trans (tupleTransport G n f).symm)

theorem newtonFaceCechAddEquiv_delta (F G : P)
    (e : ∀ S : NewtonFace, F.obj (op (openFace S)) ≃+ G.obj (op (openFace S)))
    (he : ∀ {S T : NewtonFace} (h : S ≤ T) (x : F.obj (op (openFace T))),
      e S (F.map (homOfLE (openFace_le h)).op x) =
        G.map (homOfLE (openFace_le h)).op (e T x))
    (n : ℕ) (x : AbelianCechCochain F U n) :
    newtonFaceCechAddEquiv F G e (n+1) (abelianCechDelta F U n x) =
      abelianCechDelta G U n (newtonFaceCechAddEquiv F G e n x) := by
  funext f
  let a := newtonFaceCechAddEquiv F G e n
  let b := (tupleTransport F (n+1) f).trans
    ((e (tupleFace (n+1) f)).trans (tupleTransport G (n+1) f).symm)
  change b (abelianCechDelta F U n x f) = abelianCechDelta G U n (a x) f
  rw [abelianCechDelta, map_sum, abelianCechDelta]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg ((-1 : ℤ) ^ j.val • ·)
  let t := f ∘ j.succAbove
  let h := tupleFace_delete_le n f j
  let r := (homOfLE (cechIntersection_le_precomp U f j.succAbove)).op
  let Q := tupleTransport G (n+1) f
  apply Q.injective
  change Q (Q.symm (e (tupleFace (n+1) f) (tupleTransport F (n+1) f (F.map r (x t))))) =
    Q (G.map r ((tupleTransport G n t).symm (e (tupleFace n t) (tupleTransport F n t (x t)))))
  rw [Q.apply_symm_apply]
  rw [tupleTransport_face F n f j, tupleTransport_face G n f j, he h]
  change G.map (homOfLE (openFace_le h)).op (e (tupleFace n t) (tupleTransport F n t (x t))) =
    G.map (homOfLE (openFace_le h)).op
      (tupleTransport G n t ((tupleTransport G n t).symm (e (tupleFace n t) (tupleTransport F n t (x t)))))
  rw [AddEquiv.apply_symm_apply]

/-- Exactness of the affine Čech complex is preserved by a natural
equivalence on the genuine face modules. -/
theorem newtonFaceCech_exact_of_equiv (F G : P)
    (e : ∀ S : NewtonFace, F.obj (op (openFace S)) ≃+ G.obj (op (openFace S)))
    (he : ∀ {S T : NewtonFace} (h : S ≤ T) (x : F.obj (op (openFace T))),
      e S (F.map (homOfLE (openFace_le h)).op x) =
        G.map (homOfLE (openFace_le h)).op (e T x))
    (n : ℕ)
    (hF : ∀ x : AbelianCechCochain F U (n+1), abelianCechDelta F U (n+1) x = 0 →
      ∃ y : AbelianCechCochain F U n, abelianCechDelta F U n y = x)
    (x : AbelianCechCochain G U (n+1)) (hx : abelianCechDelta G U (n+1) x = 0) :
    ∃ y : AbelianCechCochain G U n, abelianCechDelta G U n y = x := by
  let A := newtonFaceCechAddEquiv F G e (n+1)
  let z := A.symm x
  have hz : abelianCechDelta F U (n+1) z = 0 := by
    apply (newtonFaceCechAddEquiv F G e (n+2)).injective
    rw [map_zero, newtonFaceCechAddEquiv_delta F G e he]
    change abelianCechDelta G U (n+1) (A (A.symm x)) = 0
    rwa [A.apply_symm_apply]
  obtain ⟨y,hy⟩ := hF z hz
  refine ⟨newtonFaceCechAddEquiv F G e n y,?_⟩
  rw [← newtonFaceCechAddEquiv_delta F G e he, hy]
  exact A.apply_symm_apply x

#print axioms newtonFaceCech_exact_of_equiv

end
end Mumford.Cubic.Toric

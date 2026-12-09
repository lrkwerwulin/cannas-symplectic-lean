import CannasHarness.NativeWeightedTransfer

noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.NativeMixedPolarAdapter
open NativeDelzant NativeWeightedSingularChart NativeWeightedTransfer

abbrev Mixed (r s : ℕ) := RealAngleLift r × (Fin s → ℂ)

def shiftAction {r s : ℕ} (a : Fin r → ℝ) : Mixed r s ≃ₜ Mixed r s where
  toFun z := ((z.1.1 + a,z.1.2),z.2)
  invFun z := ((z.1.1 - a,z.1.2),z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def joinedCoordinates (r s : ℕ) :
    ((Fin r → ℂ) × (Fin s → ℂ)) ≃ₜ (Fin (r+s) → ℂ) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm.trans (Homeomorph.piCongrLeft (Y := fun _ : Fin (r+s) => ℂ) finSumFinEquiv)

def mixedPolar {r s : ℕ} (a c : Fin r → ℝ) :
    OpenPartialHomeomorph (Mixed r s) (Fin (r+s) → ℂ) :=
  ((shiftAction a).transOpenPartialHomeomorph
    ((geometricActionAnglePatch c).prod (OpenPartialHomeomorph.refl _))).transHomeomorph
      (joinedCoordinates r s)

theorem mixedPolar_source {r s : ℕ} (z : Mixed r s) (a c : Fin r → ℝ)
    (hpos : ∀ i, 0 < z.1.1 i + a i) (ha : z.1.2 ∈ (angleWindow c).source) :
    z ∈ (mixedPolar a c).source := by
  change ((z.1.1 + a,z.1.2) ∈ positiveAnglePatch c) ∧ z.2 ∈ univ
  exact ⟨⟨hpos,ha⟩,mem_univ _⟩

theorem standardMoment_lift_on_branch {r : ℕ} (c : Fin r → ℝ)
    (y : RealAngleLift r) (hy : y ∈ positiveAnglePatch c) :
    standardMoment (actionAngleLift y) = y.1 := by
  obtain ⟨hz,_⟩ := liftActualFreeProduct_on_patch c y hy
  rw [← actualAngleCoords_fst_eq_moment c _ hz, actualAngleCoords_left_inv c y hy]

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

def mixedWeights {r s : ℕ} (u : Fin r → E) (v : Fin s → E) : Fin (r+s) → E :=
  Sum.elim u v ∘ finSumFinEquiv.symm

theorem mixedPolar_weighted {r s : ℕ} (a c : Fin r → ℝ)
    (u : Fin r → E) (v : Fin s → E) (z : Mixed r s)
    (hz : z ∈ (mixedPolar a c).source) :
    weightedMoment (mixedWeights u v) (mixedPolar a c z) =
      (∑ i, (z.1.1 i + a i) • u i) + ∑ j, standardMoment z.2 j • v j := by
  have hpos : (z.1.1 + a,z.1.2) ∈ positiveAnglePatch c := hz.1
  let w := fun k => standardMoment (mixedPolar a c z) k • mixedWeights u v k
  change (∑ k, w k) = _
  rw [← Equiv.sum_comp finSumFinEquiv w, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hm := congrFun (standardMoment_lift_on_branch c _ hpos) i
    have hv : (mixedPolar a c z) (finSumFinEquiv (Sum.inl i)) =
        actionAngleLift (z.1.1 + a,z.1.2) i :=
      Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin (r+s) => ℂ) finSumFinEquiv _ _
    simpa only [w, mixedWeights, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      standardMoment, hv, Pi.add_apply] using congrArg (fun t : ℝ => t • u i) hm
  · apply Finset.sum_congr rfl
    intro j _
    have hv : (mixedPolar a c z) (finSumFinEquiv (Sum.inr j)) = z.2 j :=
      Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin (r+s) => ℂ) finSumFinEquiv _ _
    simp only [w, mixedWeights, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      standardMoment, hv]

/-- Repackage genuine mixed charts as diagonal charts, without imposing
a positivity or angular assumption on the original chart center. -/
def diagonalChartAt_of_mixed {r s : ℕ} {f : X → E} {x : X}
    (e : OpenPartialHomeomorph X (Mixed r s)) (hx : x ∈ e.source)
    (b : E) (u : Fin r → E) (v : Fin s → E)
    (h : ∀ z ∈ e.source, f z = b + ((∑ i, (e z).1.1 i • u i) +
      ∑ j, standardMoment (e z).2 j • v j)) :
    DiagonalChartAt f x := by
  let a := fun i => 1 - (e x).1.1 i
  let c := fun i => (e x).1.2 i - 1/2
  let ep := mixedPolar (s := s) a c
  refine ⟨r+s,e.trans ep,⟨hx,mixedPolar_source (e x) a c ?_ (angleWindow_center_source _)⟩,
    mixedWeights u v,b - ∑ i, a i • u i,?_⟩
  · intro i
    dsimp [a]
    linarith
  · intro z hz
    change z ∈ e.source ∧ e z ∈ ep.source at hz
    change f z = b - (∑ i, a i • u i) + weightedMoment (mixedWeights u v) (ep (e z))
    rw [h z hz.1,mixedPolar_weighted a c u v (e z) hz.2]
    simp only [add_smul, Finset.sum_add_distrib]
    abel

end CannasHarness.NativeMixedPolarAdapter

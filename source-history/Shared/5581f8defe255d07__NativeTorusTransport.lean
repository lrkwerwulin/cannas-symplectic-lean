import CannasHarness.NativeAddCircleAnalyticGroup

noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

/-- Transports the Lie structure on the actual source group
along an additive homeomorphism; no change to its underlying topology. -/
theorem pullChartedSpace_lieAddGroup {H E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y]
    [AddGroup X] [AddGroup Y] (I : ModelWithCorners ℝ E H)
    (n : ℕ∞ω) [LieAddGroup I n Y] (e : X ≃ₜ Y)
    (ha : ∀ x y, e (x + y) = e x + e y) :
    letI : ChartedSpace H X := pullChartedSpace e
    LieAddGroup I n X := by
  letI : ChartedSpace H X := pullChartedSpace e
  change LieAddGroup I n X
  let F : Y → X := e.symm
  have hF : ContMDiff I I n F := pullChartedSpace_symm_contMDiff I n e
  have hE : ContMDiff I I n (e : X → Y) := pullChartedSpace_contMDiff I n e
  have hz : e (0 : X) = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (e 0)).trans h)).symm
  have hn (x : X) : e (-x) = -e x := by
    apply add_right_cancel (b := e x)
    rw [← ha, neg_add_cancel, hz, neg_add_cancel]
  have hAdd : ContMDiff (I.prod I) I n (fun p : X × X => p.1 + p.2) := by
    have hy : ContMDiff (I.prod I) I n (fun p : Y × Y => p.1 + p.2) :=
      ContMDiffAdd.contMDiff_add
    have heq : (fun p : X × X => p.1 + p.2) = F ∘ (fun p : Y × Y => p.1 + p.2) ∘
        Prod.map (e : X → Y) (e : X → Y) := by
      funext p
      change p.1 + p.2 = e.symm (e p.1 + e p.2)
      rw [← ha, e.symm_apply_apply]
    rw [heq]
    exact hF.comp (hy.comp (hE.prodMap hE))
  have hNeg : ContMDiff I I n (fun x : X => -x) := by
    have hy : ContMDiff I I n (fun y : Y => -y) := LieAddGroup.contMDiff_neg
    have heq : (fun x : X => -x) = F ∘ (fun y : Y => -y) ∘ (e : X → Y) := by
      funext x
      change -x = e.symm (-e x)
      rw [← hn, e.symm_apply_apply]
    rw [heq]
    exact hF.comp (hy.comp hE)
  exact { pullChartedSpace_isManifold I n e with
    contMDiff_add := hAdd
    contMDiff_neg := hNeg }

/-- The genuine head and tail decomposition on the product topology. -/
def torusFunctionSplit (A : Type*) [TopologicalSpace A] (n : ℕ) :
    (Fin (n+1) → A) ≃ₜ A × (Fin n → A) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  continuous_toFun :=
    (continuous_apply (0 : Fin (n+1))).prodMk
      (continuous_pi (fun i => continuous_apply (Fin.succ i)))
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (continuous_fst : Continuous (Prod.fst : A × (Fin n → A) → A))
    · simpa only [Function.comp_def, Fin.cons_succ] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : A × (Fin n → A) → (Fin n → A)))

theorem torusFunctionSplit_add {A : Type*} [TopologicalSpace A] [Add A] (n : ℕ)
    (x y : Fin (n+1) → A) :
    torusFunctionSplit A n (x + y) = torusFunctionSplit A n x + torusFunctionSplit A n y := rfl

end CannasHarness.NativeDelzant

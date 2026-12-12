import CannasHarness.Chapter07ActualRelativeMoserField
import CannasHarness.Chapter07ActualOriginalTimeClock

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualRelativeMoserField
open CannasHarness.Smooth.Ch07ActualOriginalTimeClock

/-- For the actual nonlinear original family, not an affine pencil, the
true signed equation and its smooth chart coefficient on all of [0,1]. -/
theorem ActualRelativeMoserSignedRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
    (w : ℝ→Form F M 2) (η : ℝ→Form F M 1)
    (hw : Form.IsSmoothFamily w (Icc (0:ℝ) 1)) (hη : Form.IsSmoothFamily η (Icc (0:ℝ) 1))
    (hn : ∀t∈Icc (0:ℝ) 1,(w t).IsNondegenerate) :
    (∀ t∈Icc (0:ℝ) 1,∀ p : M,∀ v : F,Form.eval₂ (w t) p (relativeMoserField w η t p) v=
      -Form.eval₁ (η t) p v) ∧
    ∀ p : M,ContDiffOn ℝ ∞ (relativeMoserFieldInChart w η p) ((Icc (0:ℝ) 1)×ˢ(chartAt F p).target) :=
  ⟨fun t ht p v=>(relativeMoserField_contraction_and_unique w η t p (hn t ht)).1 v,
   relativeMoserField_chart_smooth w η (Icc (0:ℝ) 1) hw hη hn⟩

/-- No hidden reparameterization of the original t. -/
theorem ActualOriginalTimeClockRaw (ε : ℝ) (hε : 0<ε) :
    ∃ φ : ℝ→ℝ,ContDiff ℝ ∞ φ ∧ EqOn φ id (Icc (0:ℝ) 1) ∧
      MapsTo φ univ (Ioo (-ε) (1+ε)) :=
  ⟨originalTimeClock ε,originalTimeClock_smooth ε,fun _ ht=>originalTimeClock_eq_original ε hε ht,
   fun t _=>originalTimeClock_mem_collar ε hε t⟩

#print axioms ActualRelativeMoserSignedRaw
#print axioms ActualOriginalTimeClockRaw

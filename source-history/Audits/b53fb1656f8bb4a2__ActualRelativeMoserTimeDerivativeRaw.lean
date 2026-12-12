import CannasHarness.Chapter07ActualManifoldTimeDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualManifoldTimeDerivative

/-- Original closed time t (in particular both literal endpoints) and
every native chart of the same original manifold. -/
theorem ActualRelativeMoserTimeDerivativeRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
    (w : ℝ→Form F M 2) (A : ℝ→Form F M 1)
    (hw : Form.IsSmoothFamily w (Icc (0:ℝ) 1)) (hA : Form.IsSmoothFamily A (Icc (0:ℝ) 1))
    (h : ∀ t∈Icc (0:ℝ) 1,(w t-w 0).IsExteriorDerivative (A t))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (p : M) (y : F) (hy : y∈(chartAt F p).target) :
    (manifoldTimeDerivative (Icc (0:ℝ) 1) w t).inChart p y =
      extDerivWithin ((manifoldTimeDerivative (Icc (0:ℝ) 1) A t).inChart p)
        (chartAt F p).target y :=
  manifoldTimeDerivative_of_constant_deRham_primitive w A hw hA h ht p y hy

#print axioms ActualRelativeMoserTimeDerivativeRaw

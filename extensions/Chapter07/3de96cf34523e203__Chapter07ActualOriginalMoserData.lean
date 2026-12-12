import CannasHarness.Chapter07ActualCompactManifoldPrimitive
import CannasHarness.Chapter07ActualManifoldTimeDerivative
import CannasHarness.Chapter07ActualRelativeMoserField

/-! Exact simultaneous original-input data for Cannas Theorem 7.3.
The primitive, forcing covector, and jointly smooth actual signed
field are constructed together on the same original time interval and
same original manifold. No isotopy, open collar, or flow is supplied. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalMoserData
open Ch07ActualCompactManifoldPrimitive Ch07ActualManifoldTimeDerivative Ch07ActualRelativeMoserField
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IF" => 𝓘(ℝ,F)

structure ActualOriginalMoserData (w : ℝ→Form F M 2) where
  primitive : ℝ→Form F M 1
  forcing : ℝ→Form F M 1
  field : (t : ℝ)→(p : M)→TangentSpace IF p
  primitive_smooth : Form.IsSmoothFamily primitive timeInterval
  forcing_is_time_derivative : forcing=manifoldTimeDerivative timeInterval primitive
  forcing_smooth : Form.IsSmoothFamily forcing timeInterval
  primitive_exact : ∀t∈timeInterval,(w t-w 0).IsExteriorDerivative (primitive t)
  forcing_exact : ∀t∈timeInterval,(manifoldTimeDerivative timeInterval w t).IsExteriorDerivative (forcing t)
  signed_equation : ∀t∈timeInterval,∀p : M,∀v : F,
    Form.eval₂ (w t) p (field t p) v=-Form.eval₁ (forcing t) p v
  field_unique : ∀t∈timeInterval,∀p : M,∀u : F,
    (∀v : F,Form.eval₂ (w t) p u v=-Form.eval₁ (forcing t) p v)→u=field t p
  field_chart_smooth : ∀p : M,ContDiffOn ℝ ∞ (fun z : ℝ×F=>
    let q := (chartAt F p).symm z.2
    (show F→L[ℝ]F from mfderiv IF IF (chartAt F p) q) (field z.1 q))
      (timeInterval×ˢ(chartAt F p).target)

variable [T2Space M] [CompactSpace M]

/-- From precisely the original original-time symplectic family and
constant class, construct its actual signed Moser data, in all original
charts, including both endpoints and the empty-manifold case. -/
theorem exists_actual_original_moser_data (w : ℝ→Form F M 2)
    (hw : Form.IsSmoothFamily w timeInterval)
    (h : ∀t∈timeInterval,(w t).IsSymplectic∧Form.Cohomologous (k:=1) (w t) (w 0)) :
    Nonempty (ActualOriginalMoserData w) := by
  obtain ⟨a,ha,hdA⟩ := exists_actual_smooth_primitive_of_constant_deRham w hw (fun t ht=>(h t ht).2)
  let η := manifoldTimeDerivative timeInterval a
  let X := relativeMoserField w η
  have hInt : (interior timeInterval).Nonempty := by
    rw [timeInterval,interior_Icc]
    exact ⟨1/2,by norm_num⟩
  have hUnique : UniqueDiffOn ℝ timeInterval := uniqueDiffOn_convex (convex_Icc 0 1) hInt
  have hη : Form.IsSmoothFamily η timeInterval := manifoldTimeDerivative_smoothFamily hUnique a ha
  have hn : ∀t∈timeInterval,(w t).IsNondegenerate := fun t ht=>(h t ht).1.2.2
  refine ⟨⟨a,η,X,ha,rfl,hη,hdA,?_,?_,?_,?_⟩⟩
  · intro t ht
    exact manifoldTimeDerivative_of_constant_deRham_primitive w a hw ha hdA ht
  · intro t ht p v
    exact (relativeMoserField_contraction_and_unique w η t p (hn t ht)).1 v
  · intro t ht p u hu
    exact (relativeMoserField_contraction_and_unique w η t p (hn t ht)).2 u hu
  · intro p
    refine (relativeMoserField_chart_smooth w η timeInterval hw hη hn p).congr ?_
    intro z hz
    exact relativeMoserField_native_chart w η z.1 p hz.2 (hn z.1 hz.1)

#print axioms exists_actual_original_moser_data
end CannasHarness.Smooth.Ch07ActualOriginalMoserData

import CannasHarness.Chapter28AmbientNativeOneParameterComparison
import CannasHarness.Chapter28NativeAmbientUnitCircleDirections

/-! A true original-G unit-period circle is ACTUALLY an integral
primitive vector of the SAME original ambient return lattice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCircleAmbientPrimitive
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28NativeAmbientUnitCircleDirections
open CannasHarness.Chapter28AmbientNativeOneParameterComparison
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)
variable (A : NativeAmbientPeriodData D G)

/-- Literal primitive lattice vector: no factor by a nonunit INTEGER
inside the ACTUAL full ambient return kernel, not merely a real span. -/
def NativeAmbientPrimitivePeriod (b : D) : Prop :=
  b∈A.lattice ∧ b≠0 ∧ ∀(m : ℤ)(v : D),v∈A.lattice→b=m•v→IsUnit m

/-- The exact original circle and actual ambient exponential coincide
for every real time; angular normalization remains exactly2πt. -/
theorem actual_native_circle_curve_eq_ambient (b : D)
    (c : NativeUnitPeriodCircleDirection (G := G) b) :
    (fun t : ℝ ↦ c.circle (Circle.exp (2*Real.pi*t)))=actualAmbientOneParameter A b := by
  apply actual_native_oneparameter_eq_ambient A b _ _ _ c.native_smooth c.native_jet
  · rw [mul_zero,Circle.exp_zero]
    exact c.circle.map_one
  · intro t s
    rw [mul_add,Circle.exp_add]
    exact c.circle.map_mul _ _

theorem actual_native_circle_ambient_time_kernel (b : D)
    (c : NativeUnitPeriodCircleDirection (G := G) b) (t : ℝ) :
    A.exponential (t•b)=1 ↔ ∃m : ℤ,t=(m : ℝ) := by
  have he := congrFun (actual_native_circle_curve_eq_ambient A b c) t
  change c.circle (Circle.exp (2*Real.pi*t))=A.exponential (t•b) at he
  rw [← he]
  exact c.native_time_kernel t

theorem actual_native_circle_mem_ambient_lattice (b : D)
    (c : NativeUnitPeriodCircleDirection (G := G) b) : b∈A.lattice := by
  apply (A.lattice_iff b).mpr
  have he := (actual_native_circle_ambient_time_kernel A b c 1).mpr ⟨1,by simp⟩
  simpa only [one_smul] using he

/-- Primitivity is PROVED using the exact time-return kernel. In
particular a period vector divided by a nonunit integer cannot return. -/
theorem actual_native_circle_primitive_in_ambient (b : D)
    (c : NativeUnitPeriodCircleDirection (G := G) b) : NativeAmbientPrimitivePeriod A b := by
  refine ⟨actual_native_circle_mem_ambient_lattice A b c,c.nonzero,?_⟩
  intro m v hv hb
  have hm : m≠0 := by
    intro hz
    apply c.nonzero
    rw [hb,hz,zero_smul]
  have hmR : (m : ℝ)≠0 := by exact_mod_cast hm
  have hScale : ((m : ℝ)⁻¹)•b=v := by
    rw [hb,← Int.cast_smul_eq_zsmul ℝ,smul_smul,inv_mul_cancel₀ hmR,one_smul]
  have hRet : A.exponential (((m : ℝ)⁻¹)•b)=1 := by
    rw [hScale]
    exact (A.lattice_iff v).mp hv
  obtain ⟨k,hk⟩ := (actual_native_circle_ambient_time_kernel A b c ((m : ℝ)⁻¹)).mp hRet
  have hReal : (m : ℝ)*(k : ℝ)=1 := by
    rw [← hk]
    exact mul_inv_cancel₀ hmR
  have hInt : m*k=1 := by exact_mod_cast hReal
  exact IsUnit.of_mul_eq_one k hInt

end CannasHarness.Chapter28NativeCircleAmbientPrimitive

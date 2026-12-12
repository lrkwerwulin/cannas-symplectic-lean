import CannasHarness.Chapter07ActualCompactAmbientSmoothPrimitive

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped ContDiff

namespace CannasHarness.Chapter07CompactAmbientPrimitiveRaw
open Chapter07ActualCompactAmbientSmoothPrimitive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- Exposes only the original closed-interval ambient smoothness and
pointwise existence of a true de Rham primitive, not any hidden
cover/local data. The SAME open V works for every time. -/
theorem literal_ambient_closed_interval_primitive
    (K W : Set E) (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (I×ˢW))
    (hExact : ∀t∈I,∃L : E→A₁,ContDiffOn ℝ ∞ L W ∧∀x∈W,extDeriv L x=B (t,x)) :
    ∃V : Set E,IsOpen V ∧ K⊆V ∧ V⊆W ∧
      ∃L : ℝ×E→A₁,ContDiffOn ℝ ∞ L (I×ˢV) ∧∀t∈I,∀x∈V,
        extDeriv (fun y=>L (t,y)) x=B (t,x) := by
  have hI : (interior I).Nonempty := by
    rw [interior_Icc]
    exact ⟨1/2,by norm_num⟩
  exact exists_actual_smooth_primitive_near_compact I isClosed_Icc (convex_Icc _ _) hI
    K W hK hW hKW B hB hExact

#print axioms literal_ambient_closed_interval_primitive
#print axioms CannasHarness.Chapter07ActualAmbientOneFormDescent.exists_smooth_ambient_primitive_from_corrected_overlap
#print axioms exists_actual_smooth_primitive_near_compact
end CannasHarness.Chapter07CompactAmbientPrimitiveRaw


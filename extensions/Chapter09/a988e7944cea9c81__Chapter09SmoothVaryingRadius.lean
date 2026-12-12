import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09SmoothVaryingRadius
variable {F N V : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Positive radii whose actual entire fiber ball lies in the given
open neighborhood, not a supplied numerical radius bound. -/
def admissible (O : Set (N×V)) (p : N) : Set ℝ :=
  {r | 0<r ∧ ∀ v : V, ‖v‖<r → (p,v)∈O}

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N] in
omit [TopologicalSpace N] [NormedSpace ℝ V] in
theorem admissible_convex (O : Set (N×V)) (p : N) : Convex ℝ (admissible O p) := by
  intro a ha b hb s t hs ht hst
  refine ⟨(convex_Ioi (0:ℝ)) ha.1 hb.1 hs ht hst,?_⟩
  intro v hv
  change ‖v‖<s*a+t*b at hv
  rcases le_total a b with hab | hba
  · apply hb.2 v
    apply lt_of_lt_of_le hv
    calc
      s*a+t*b ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hab hs) le_rfl
      _ = (s+t)*b := by ring
      _ = b := by rw [hst,one_mul]
  · apply ha.2 v
    apply lt_of_lt_of_le hv
    calc
      s*a+t*b ≤ s*a+t*a := add_le_add le_rfl (mul_le_mul_of_nonneg_left hba ht)
      _ = (s+t)*a := by ring
      _ = a := by rw [hst,one_mul]

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N] in
omit [NormedSpace ℝ V] in
theorem locally_admissible (O : Set (N×V)) (hO : IsOpen O)
    (hzero : ∀ p : N,(p,0)∈O) (p : N) :
    ∃ r : ℝ, ∀ᶠ q in 𝓝 p,r∈admissible O q := by
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds (hzero p))
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r,Filter.mem_of_superset hU ?_⟩
  intro q hq
  exact ⟨hr,fun v hv=>hUW ⟨hq,hrW (by simpa only [mem_ball_zero_iff] using hv)⟩⟩

omit [NormedSpace ℝ V] in
/-- An actual globally defined positive SMOOTH varying radius is
constructed from the original open zero neighborhood by smooth
partition-of-unity convex selection. No radius function is supplied. -/
theorem exists_smooth_radius [T2Space N] [SigmaCompactSpace N]
    (O : Set (N×V)) (hO : IsOpen O) (hzero : ∀ p : N,(p,0)∈O) :
    ∃ ρ : N→ℝ, ContMDiff IF IR ∞ ρ ∧
      (∀ p : N,0<ρ p) ∧
      ∀ (p : N) (v : V),‖v‖<ρ p → (p,v)∈O := by
  obtain ⟨ρ,hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const IF
    (admissible_convex O) (locally_admissible O hO hzero)
  exact ⟨ρ,ρ.contMDiff,fun p=>(hρ p).1,fun p v hv=>(hρ p).2 v hv⟩

def radiusTube (ρ : N→ℝ) : Set (N×V) := {z | ‖z.2‖<ρ z.1}

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N] in
omit [NormedSpace ℝ V] in
theorem radiusTube_open {ρ : N→ℝ} (hρ : Continuous ρ) :
    IsOpen (radiusTube (V := V) ρ) :=
  isOpen_lt (continuous_norm.comp continuous_snd) (hρ.comp continuous_fst)

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N] in
omit [TopologicalSpace N] in
theorem radiusTube_fiber_convex (ρ : N→ℝ) (p : N) :
    Convex ℝ {v : V | (p,v)∈radiusTube ρ} := by
  have hset : {v : V | (p,v)∈radiusTube ρ}=ball (0:V) (ρ p) := by
    ext v
    simp only [radiusTube,mem_setOf_eq,mem_ball_zero_iff]
  rw [hset]
  exact convex_ball (0:V) (ρ p)

#print axioms admissible_convex
#print axioms locally_admissible
#print axioms exists_smooth_radius
#print axioms radiusTube_open
#print axioms radiusTube_fiber_convex
end CannasHarness.Smooth.Ch09SmoothVaryingRadius

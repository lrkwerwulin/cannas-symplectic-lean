import CannasHarness.Chapter05NativeConvexFlight
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Isometry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch05CompactRayExit
open Ch05NativeConvexFlight
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual physical-time straight ray. -/
def ray (p v:V) (τ:ℝ):V:=p+τ • v

theorem ray_continuous (p v:V):Continuous (ray p v) := by unfold ray;fun_prop

/-- A unit-speed physical ray is a genuine isometric embedding of R. -/
theorem ray_isometry (p v:V) (hv:‖v‖=1):Isometry (ray p v) := by
  apply Isometry.of_dist_eq
  intro s t
  simp only [ray,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,hv,mul_one]

/-- The actual positive chord on a unit ray has its original direction. -/
theorem ray_chord_direction (p v:V) (hv:‖v‖=1) (L:ℝ) (hL:0<L):
    unitDirection p (ray p v L)=v := by
  rw [unitDirection,ray,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos hL,hv,mul_one,smul_smul,inv_mul_cancel₀ (ne_of_gt hL),one_smul]

theorem ray_chord_length (p v:V) (hv:‖v‖=1) (L:ℝ) (hL:0<L):
    ‖ray p v L-p‖=L := by
  simp only [ray,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hL,hv,mul_one]

/-- Constructed actual first collision, full nonnegative ray occupancy,
and physical free-flight geometry. No such data is an input. -/
structure PositiveRayExit (K:Set V) (p v:V) (L:ℝ):Prop where
  positive:0<L
  endpoint:ray p v L∈frontier K
  maximum:∀ τ,0≤τ → ray p v τ∈K → τ≤L
  inside:∀ τ,τ∈Ioo 0 L → ray p v τ∈interior K
  occupancy:∀ τ,0≤τ → (ray p v τ∈K ↔ τ≤L)
  boundary:∀ τ,0<τ → (ray p v τ∈frontier K ↔ τ=L)
  direction:unitDirection p (ray p v L)=v
  length:‖ray p v L-p‖=L

/-- Genuine global first positive collision from compactness and true
inward entry. The entry hypothesis only supplies an INTERIOR ray point,
never an exit time/point, boundary collision, inverse or continuity. -/
theorem exists_positive_ray_exit (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (p v:V) (hp:p∈frontier K) (hv:‖v‖=1)
    (hin:∃ δ:ℝ,0<δ ∧ ray p v δ∈interior K):
    ∃ L:ℝ,PositiveRayExit K p v L := by
  have hclosed:=hK.isClosed
  have hpK:p∈K := by rw [hclosed.frontier_eq] at hp;exact hp.1
  let T:Set ℝ:=(ray p v) ⁻¹' K ∩ Ici 0
  have hT:IsCompact T := ((ray_isometry p v hv).isClosedEmbedding.isCompact_preimage hK).inter_right isClosed_Ici
  obtain ⟨δ,hδ,hδi⟩:=hin
  have hδK:ray p v δ∈K:=interior_subset hδi
  have hδT:δ∈T:=⟨hδK,hδ.le⟩
  obtain ⟨L,hLT,hmax⟩:=hT.exists_isMaxOn ⟨δ,hδT⟩ continuousOn_id
  have hL:0<L:=lt_of_lt_of_le hδ (hmax hδT)
  have hmaximum (τ:ℝ) (hτ:0≤τ) (hmem:ray p v τ∈K):τ≤L:=hmax ⟨hmem,hτ⟩
  have hend:ray p v L∈frontier K := by
    rw [hclosed.frontier_eq]
    refine ⟨hLT.1,?_⟩
    intro hi
    have hn:(ray p v) ⁻¹' interior K∈𝓝 L :=
      (ray_continuous p v).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)
    obtain ⟨a,b,hLab,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hn
    have hh:ray p v ((L+b)/2)∈interior K:=hsub ⟨by linarith [hLab.1,hLab.2],by linarith [hLab.2]⟩
    have hm:=hmaximum ((L+b)/2) (by linarith [hLab.2]) (interior_subset hh)
    linarith [hLab.2]
  have hlen:=ray_chord_length p v hv L hL
  have hdir:=ray_chord_direction p v hv L hL
  have hne:p≠ray p v L := by
    intro heq
    have hh:=hlen
    rw [←heq,sub_self,norm_zero] at hh
    linarith
  have hf (τ:ℝ):unitFlight p (ray p v L) τ=ray p v τ := by rw [unitFlight,hdir];rfl
  have hinside (τ:ℝ) (hτ:τ∈Ioo 0 L):ray p v τ∈interior K := by
    rw [←hf τ]
    apply flight_interior K hclosed hs p _ hp hend hne τ
    rwa [hlen]
  have hocc (τ:ℝ) (hτ:0≤τ):ray p v τ∈K ↔ τ≤L := by
    constructor
    · exact hmaximum τ hτ
    · intro hle
      by_cases h0:τ=0
      · simpa only [ray,h0,zero_smul,add_zero] using hpK
      by_cases h1:τ=L
      · rw [h1]
        exact hLT.1
      exact interior_subset (hinside τ ⟨lt_of_le_of_ne hτ (Ne.symm h0),lt_of_le_of_ne hle h1⟩)
  have hbound (τ:ℝ) (hτ:0<τ):ray p v τ∈frontier K ↔ τ=L := by
    constructor
    · intro hb
      have hbK:ray p v τ∈K := by rw [hclosed.frontier_eq] at hb;exact hb.1
      have hle:=hmaximum τ hτ.le hbK
      by_contra heq
      exact hb.2 (hinside τ ⟨hτ,lt_of_le_of_ne hle heq⟩)
    · intro heq
      rw [heq]
      exact hend
  exact ⟨L,⟨hL,hend,hmaximum,hinside,hocc,hbound,hdir,hlen⟩⟩

/-- The constructed first positive collision duration is unique. -/
theorem positive_ray_exit_unique (K:Set V) (p v:V) (L M:ℝ)
    (hL:PositiveRayExit K p v L) (hM:PositiveRayExit K p v M):L=M :=
  (hM.boundary L hL.positive).1 hL.endpoint

#print axioms ray_continuous
#print axioms ray_isometry
#print axioms ray_chord_direction
#print axioms ray_chord_length
#print axioms exists_positive_ray_exit
#print axioms positive_ray_exit_unique
end CannasHarness.Smooth.Ch05CompactRayExit

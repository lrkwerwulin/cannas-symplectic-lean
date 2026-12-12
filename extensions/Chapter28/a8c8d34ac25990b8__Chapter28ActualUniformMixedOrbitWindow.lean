import CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
import Mathlib.Topology.MetricSpace.Pseudo.Pi
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
noncomputable section
open Set Function Topology Metric
namespace CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28FiniteComplexRealSlice

variable {I J : Type} [Fintype I] [Fintype J]

/-- A genuine ambient open containing the whole original mixed
zero-slice orbit contains a single product window on which the BEHAVIOR
OF EVERY angle is included, with uniform complex radius. -/
theorem exists_actualUniformMixedOrbitWindow (W : Set (StockMixedCell I J)) (hW : IsOpen W)
    (p : J→ℝ) (hp : ∀t : J→Circle,(t,p,(0:I→ℂ))∈W) :
    ∃ U : Set (J→ℝ),IsOpen U ∧ p∈U ∧ ∃r : ℝ,0<r ∧ actualMixedSeamWindow (I:=I) U r⊆W := by
  let s : Set (J→Circle) := univ
  let q : (J→ℝ)×(I→ℂ) := (p,0)
  have hK : IsCompact s := isCompact_univ
  have hS : s×ˢ({q}:Set ((J→ℝ)×(I→ℂ)))⊆W := by
    rintro ⟨t,y⟩ hy
    have he : y=q := mem_singleton_iff.mp hy.2
    rw [he]
    exact hp t
  obtain ⟨A,B,_hA,hB,hA₀,hB₀,hIn⟩ := generalized_tube_lemma hK isCompact_singleton hW hS
  have hq : q∈B := hB₀ (mem_singleton q)
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB q hq
  refine ⟨ball p r,isOpen_ball,mem_ball_self hr,r,hr,?_⟩
  intro x hx
  apply hIn
  refine ⟨hA₀ (mem_univ _),hrB ?_⟩
  change x.2∈ball (p,(0 : I→ℂ)) r
  rw [←ball_prod_same]
  refine ⟨hx.2.1,?_⟩
  change dist x.2.2 (0:I→ℂ)<r
  rw [dist_pi_lt_iff hr]
  intro i
  have hi := hx.2.2 i (mem_univ i)
  change ‖x.2.2 i‖<r at hi
  simpa only [Pi.zero_apply,dist_zero_right] using hi

end CannasHarness.Chapter28ActualUniformMixedOrbitWindow

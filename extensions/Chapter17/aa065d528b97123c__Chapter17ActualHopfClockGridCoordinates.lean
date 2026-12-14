import CannasHarness.Chapter17ActualHopfCubeOrientedBeta
import Mathlib.Topology.Order.Compact

/-! Physical rectangular coordinates on the actual Hopf cube:
the clock has length 1 and the three spatial directions have length 2.
All line segments and boundary evaluation maps use this same frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
open Set

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo

def hopfClockGridWidth (q : Fin 4) : ℝ := Fin.cases 1 (fun _ => 2) q
def hopfClockGridLeft (q : Fin 4) : ℝ := Fin.cases 0 (fun _ => -1) q

theorem hopfClockGridWidth_pos (q : Fin 4) : 0 < hopfClockGridWidth q := by
  refine Fin.cases ?_ (fun i => ?_) q
  · norm_num [hopfClockGridWidth]
  · norm_num [hopfClockGridWidth]

theorem hopfClockGridWidth_le_two (q : Fin 4) : hopfClockGridWidth q ≤ 2 := by
  refine Fin.cases ?_ (fun i => ?_) q
  · norm_num [hopfClockGridWidth]
  · norm_num [hopfClockGridWidth]

def hopfClockGridPoint (u : Fin 4 → ℝ) : HopfClockPlane :=
  (u 0,fun i : Fin 3 => 2 * u i.succ - 1)

theorem hopfClockGridPoint_continuous : Continuous hopfClockGridPoint :=
  (continuous_apply 0).prodMk (continuous_pi fun _ =>
    (continuous_const.mul (continuous_apply _)).sub continuous_const)

theorem hopfClockGridPoint_component (q : Fin 4) (u : Fin 4 → ℝ) :
    hopfCubeClockComponent q (hopfClockGridPoint u) =
      hopfClockGridLeft q + hopfClockGridWidth q * u q := by
  refine Fin.cases ?_ (fun i => ?_) q
  · change u 0 = 0+1*u 0
    ring
  · change 2*u i.succ-1 = -1+2*u i.succ
    ring

theorem hopfClockGridPoint_actual_line (q : Fin 4) (u : Fin 4 → ℝ) (s : ℝ) :
    hopfClockGridPoint (Fin.insertNth q (u q+s) (Fin.removeNth q u)) =
      hopfClockGridPoint u + (hopfClockGridWidth q * s) • hopfCubeClockBasis q := by
  apply hopfCubeClockComponent_separates
  rw [Fin.forall_iff_succAbove q]
  constructor
  · simp only [hopfClockGridPoint_component,Fin.insertNth_apply_same,map_add,map_smul,
      hopfCubeClockComponent_basis,if_true,smul_eq_mul,mul_one]
    ring
  · intro i
    simp only [hopfClockGridPoint_component,Fin.insertNth_apply_succAbove,Fin.removeNth_apply,
      map_add,map_smul,hopfCubeClockComponent_basis,if_neg (Fin.succAbove_ne q i),
      smul_zero,add_zero]

theorem hopfClockGridBasis_norm (q : Fin 4) : ‖hopfCubeClockBasis q‖ = 1 := by
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [hopfCubeClockBasis,Prod.norm_def]
  · simp [hopfCubeClockBasis,Prod.norm_def,Pi.norm_single]

def HopfClockGridBox : Set HopfClockPlane :=
  hopfClockGridPoint '' Icc (0 : Fin 4 → ℝ) 1

def HopfClockGridCentralBox : Set HopfClockPlane :=
  hopfClockGridPoint '' Icc (fun _ : Fin 4 => (1:ℝ)/4) (fun _ : Fin 4 => (1:ℝ)/2)

theorem hopfClockGridBox_compact : IsCompact HopfClockGridBox :=
  isCompact_Icc.image hopfClockGridPoint_continuous

theorem hopfClockGridCentralBox_compact : IsCompact HopfClockGridCentralBox :=
  isCompact_Icc.image hopfClockGridPoint_continuous

theorem hopfClockGridCentralBox_nonempty : HopfClockGridCentralBox.Nonempty := by
  refine ⟨hopfClockGridPoint (fun _ => (1:ℝ)/4),_,⟨le_rfl,?_⟩,rfl⟩
  intro i
  norm_num

theorem hopfClockGridBox_is_literal_closed_box (z : HopfClockPlane) :
    z ∈ HopfClockGridBox ↔ z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ HopfSpatialClosedCube := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨hu.1 0,hu.2 0⟩,?_⟩
    intro i
    change (-1:ℝ) ≤ 2*u i.succ-1 ∧ 2*u i.succ-1 ≤ 1
    have h0 : 0 ≤ u i.succ := hu.1 i.succ
    have h1 : u i.succ ≤ 1 := hu.2 i.succ
    constructor <;> linarith only [h0,h1]
  · rintro ⟨ht,hx⟩
    let u : Fin 4 → ℝ := Fin.cases z.1 (fun i => (z.2 i+1)/2)
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro j
      refine Fin.cases ht.1 (fun i => ?_) j
      change 0 ≤ (z.2 i+1)/2
      linarith only [(hx i).1]
    · intro j
      refine Fin.cases ht.2 (fun i => ?_) j
      change (z.2 i+1)/2 ≤ 1
      linarith only [(hx i).2]
    · apply Prod.ext
      · rfl
      · funext i
        change 2*((z.2 i+1)/2)-1 = z.2 i
        ring

theorem hopfClockGridCentralBox_spatial_interior (z : HopfClockPlane)
    (hz : z ∈ HopfClockGridCentralBox) : z.2 ∈ HopfSpatialOpenCube := by
  obtain ⟨u,hu,rfl⟩ := hz
  intro i
  change (-1:ℝ) < 2*u i.succ-1 ∧ 2*u i.succ-1 < 1
  have h0 : (1:ℝ)/4 ≤ u i.succ := hu.1 i.succ
  have h1 : u i.succ ≤ (1:ℝ)/2 := hu.2 i.succ
  constructor <;> linarith only [h0,h1]

#print axioms hopfClockGridPoint_component
#print axioms hopfClockGridPoint_actual_line
#print axioms hopfClockGridBasis_norm
#print axioms hopfClockGridBox_compact
#print axioms hopfClockGridCentralBox_compact
#print axioms hopfClockGridCentralBox_nonempty
#print axioms hopfClockGridBox_is_literal_closed_box
#print axioms hopfClockGridCentralBox_spatial_interior

end CannasHarness.Ch17ActualHopf

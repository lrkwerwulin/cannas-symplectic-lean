import CannasHarness.Chapter17ActualHopfClockGridTelescoping

/-! Literal actual-product boundary frame and total mesh audit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

noncomputable section
open scoped BigOperators
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo

namespace Audit.HopfGridFaces

theorem raw_hopf_rectangle_is_literal_original_box (z : HopfClockPlane) :
    z ∈ HopfClockGridBox ↔ (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ ∀ i, -1 ≤ z.2 i ∧ z.2 i ≤ 1 :=
  hopfClockGridBox_is_literal_closed_box z

theorem raw_hopf_actual_primitive_wedge_face_evals_equal
    (A : HopfNativeCotangentField) (Ω : HopfProductNativeBilinearField)
    (hΩ : HopfNativeFiberSkew Ω) (q : Fin 4) (u : Fin 3 → ℝ) :
    let F : ℝ → HopfClockPlane := fun s =>
      let a := Fin.insertNth (α:=fun _ : Fin 4 => ℝ) q s u
      (a 0,fun i : Fin 3 => 2*a i.succ - 1)
    (hopfActualCubeBeta A Ω (F 1)) (Fin.removeNth q hopfCubeClockBasis) =
      (hopfActualCubeBeta A Ω (F 0)) (Fin.removeNth q hopfCubeClockBasis) :=
  hopfClockGridFaceSlot_pair_equal _ (hopfActualBeta_has_literal_grid_face_conditions A Ω hΩ) q u

theorem raw_hopf_actual_primitive_wedge_directional_normalization
    (A : HopfNativeCotangentField) (Ω : HopfProductNativeBilinearField)
    (hΩ : HopfNativeFiberSkew Ω) (n : ℕ) [NeZero n] :
    let B := hopfActualCubeBeta A Ω
    (∑ x : Fin 4 → Fin n, ∑ q : Fin 4,
      let u : Fin 3 → ℝ := fun j => (((x (q.succAbove j)).val):ℝ)/(n:ℝ)
      let F : ℝ → HopfClockPlane := fun s =>
        let a := Fin.insertNth (α:=fun _ : Fin 4 => ℝ) q s u
        (a 0,fun i : Fin 3 => 2*a i.succ-1)
      let f := fun t => B (F t) (Fin.removeNth q hopfCubeClockBasis)
      (-1:ℝ)^q.val * (((n:ℝ) / Fin.cases (1:ℝ) (fun _ : Fin 3 => 2) q) *
        (f ((↑((x q).val+1):ℝ)/(n:ℝ)) - f ((((x q).val):ℝ)/(n:ℝ))))) = 0 :=
  hopfClockGrid_actual_oriented_sum_zero _ (hopfActualBeta_has_literal_grid_face_conditions A Ω hΩ) n

#print axioms raw_hopf_rectangle_is_literal_original_box
#print axioms raw_hopf_actual_primitive_wedge_face_evals_equal
#print axioms raw_hopf_actual_primitive_wedge_directional_normalization

end Audit.HopfGridFaces

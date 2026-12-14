import CannasHarness.Chapter25ActualComplexUnitDiskRadialInverse
import CannasHarness.Chapter25ActualSU2FirstPairRealLinearBlock

/-! Exact nonlinear inversion of the literal (0,1) response of the
fixed-diagonal first pair. This is one matrix entry, not the full word. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25SU2

def nativeFirstPairRadialResponse (z : Circle) (w : ℂ) : ℂ :=
  (fixedDiagonalFirstCommPath z w 1).val 0 1

theorem nativeFirstPairRadialResponse_eq (z : Circle) (w : ℂ) :
    nativeFirstPairRadialResponse z w = (fixedDiagonalPhase z-1)*complexRadialResponse w := by
  unfold nativeFirstPairRadialResponse
  rw [fixedDiagonalFirstCommPath_offDiagonal_exact,← Complex.ofReal_pow]
  have hk : su2CommNormalizer 1 w ^ 2 = (1+Complex.normSq w)⁻¹ := by
    unfold su2CommNormalizer commutatorRadicand
    rw [inv_pow,one_pow,one_mul,Real.sq_sqrt (add_nonneg zero_le_one (Complex.normSq_nonneg w))]
  rw [hk]
  simp only [Complex.ofReal_one,mul_one,complexRadialResponse,Complex.real_smul]
  ring

def nativeFirstPairTargetDisk (z : Circle) : Set ℂ :=
  Metric.ball 0 (‖fixedDiagonalPhase z-1‖/2)

theorem nativeFirstPairTargetDisk_norm (z : Circle) (s : ℂ) :
    s ∈ nativeFirstPairTargetDisk z ↔ ‖s‖ < ‖fixedDiagonalPhase z-1‖/2 := by
  rw [nativeFirstPairTargetDisk,Metric.mem_ball,dist_zero_right]

private theorem block_maps_half_disk_iff (z : Circle) (hz : z^2 ≠ 1) (s : ℂ) :
    s ∈ radialHalfDisk ↔ fixedDiagonalFirstRealBlock z hz s ∈ nativeFirstPairTargetDisk z := by
  rw [radialHalfDisk_norm,nativeFirstPairTargetDisk_norm,fixedDiagonalFirstRealBlock_apply,norm_mul]
  have hμ : 0 < ‖fixedDiagonalPhase z-1‖ :=
    norm_pos_iff.mpr (fixedDiagonalFirstBlock_scalar_ne_zero z hz)
  rw [show ‖fixedDiagonalPhase z-1‖/2 = ‖fixedDiagonalPhase z-1‖*(1/2 : ℝ) by ring]
  exact (mul_lt_mul_iff_of_pos_left hμ).symm

def nativeFirstPairRadialHomeomorph (z : Circle) (hz : z^2 ≠ 1) :
    ↥radialUnitDisk ≃ₜ ↥(nativeFirstPairTargetDisk z) :=
  complexRadialDiskHomeomorph.trans
    ((fixedDiagonalFirstRealBlock z hz).toHomeomorph.subtype (block_maps_half_disk_iff z hz))

theorem nativeFirstPairRadialHomeomorph_apply (z : Circle) (hz : z^2 ≠ 1)
    (w : ↥radialUnitDisk) :
    (nativeFirstPairRadialHomeomorph z hz w).val = nativeFirstPairRadialResponse z w.val :=
  (nativeFirstPairRadialResponse_eq z w.val).symm

theorem nativeFirstPairRadialHomeomorph_inv_apply (z : Circle) (hz : z^2 ≠ 1)
    (s : ↥(nativeFirstPairTargetDisk z)) :
    ((nativeFirstPairRadialHomeomorph z hz).symm s).val =
      let q := (fixedDiagonalPhase z-1)⁻¹*s.val
      (2/(1+Real.sqrt (1-4*Complex.normSq q)) : ℝ) • q := rfl

theorem nativeFirstPairRadialResponse_target_iff_existsUnique
    (z : Circle) (hz : z^2 ≠ 1) (s : ℂ) :
    ‖s‖ < ‖fixedDiagonalPhase z-1‖/2 ↔
      ∃! w : ℂ, ‖w‖ < 1 ∧ nativeFirstPairRadialResponse z w = s := by
  let E := nativeFirstPairRadialHomeomorph z hz
  constructor
  · intro hs
    let y : ↥(nativeFirstPairTargetDisk z) := ⟨s,(nativeFirstPairTargetDisk_norm z s).mpr hs⟩
    let x := E.symm y
    have hxy : E x = y := E.apply_symm_apply y
    refine ⟨x.val,⟨(radialUnitDisk_norm x.val).mp x.property,?_⟩,?_⟩
    · exact (nativeFirstPairRadialHomeomorph_apply z hz x).symm.trans
        (congrArg Subtype.val hxy)
    · intro w hw
      let a : ↥radialUnitDisk := ⟨w,(radialUnitDisk_norm w).mpr hw.1⟩
      have ha : E a = y := Subtype.ext
        ((nativeFirstPairRadialHomeomorph_apply z hz a).trans hw.2)
      exact congrArg Subtype.val (E.injective (ha.trans hxy.symm))
  · rintro ⟨w,⟨hw,he⟩,_⟩
    let a : ↥radialUnitDisk := ⟨w,(radialUnitDisk_norm w).mpr hw⟩
    have ht := (E a).property
    change (nativeFirstPairRadialHomeomorph z hz a).val ∈ nativeFirstPairTargetDisk z at ht
    rw [nativeFirstPairRadialHomeomorph_apply,he] at ht
    exact (nativeFirstPairTargetDisk_norm z s).mp ht

#print axioms nativeFirstPairRadialResponse_eq
#print axioms nativeFirstPairRadialHomeomorph
#print axioms nativeFirstPairRadialHomeomorph_inv_apply
#print axioms nativeFirstPairRadialResponse_target_iff_existsUnique
end CannasHarness.Smooth.Ch25SU2

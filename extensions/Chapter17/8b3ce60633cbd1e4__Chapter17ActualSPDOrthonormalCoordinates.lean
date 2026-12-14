import CannasHarness.Chapter17ActualVariableMetricHodgePairing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A genuine positively oriented orthonormal basis for the literal
SPD matrix of the real chart, as an actual matrix of coordinate rows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1900000

noncomputable section
open scoped Matrix BigOperators

namespace CannasHarness.Ch17HodgeStar

variable {d : ℕ}

/-- Isolate the new norm, not the underlying literal real vectors
or their algebraic operations. -/
private def SPDCoordinateCarrier (d : ℕ) := CoordSpace d

private instance spdCoordinateAddGroup (d : ℕ) : AddCommGroup (SPDCoordinateCarrier d) :=
  inferInstanceAs (AddCommGroup (CoordSpace d))

private instance spdCoordinateModule (d : ℕ) : Module ℝ (SPDCoordinateCarrier d) :=
  inferInstanceAs (Module ℝ (CoordSpace d))

private instance spdCoordinateFinite (d : ℕ) : FiniteDimensional ℝ (SPDCoordinateCarrier d) :=
  inferInstanceAs (FiniteDimensional ℝ (CoordSpace d))

private abbrev spdCoordinateVector (x : SPDCoordinateCarrier d) : CoordSpace d := x

@[implicit_reducible]
private def actualSPDCoordinateCore (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) :
    InnerProductSpace.Core ℝ (SPDCoordinateCarrier d) where
  inner x y := spdCoordinateVector x ⬝ᵥ (G *ᵥ spdCoordinateVector y)
  conj_inner_symm x y := by
    simpa only [RCLike.conj_to_real,hG.1] using
      (Matrix.dotProduct_transpose_mulVec G (spdCoordinateVector x) (spdCoordinateVector y)).symm
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    by_cases h : spdCoordinateVector x = 0
    · simp [h]
    · exact (hG.2 _ h).le
  add_left x y z := by
    change (spdCoordinateVector x + spdCoordinateVector y) ⬝ᵥ (G *ᵥ spdCoordinateVector z) =
      spdCoordinateVector x ⬝ᵥ (G *ᵥ spdCoordinateVector z) +
        spdCoordinateVector y ⬝ᵥ (G *ᵥ spdCoordinateVector z)
    exact add_dotProduct (spdCoordinateVector x) (spdCoordinateVector y) (G *ᵥ spdCoordinateVector z)
  smul_left x y r := by
    change (r • spdCoordinateVector x) ⬝ᵥ (G *ᵥ spdCoordinateVector y) =
      starRingEnd ℝ r * (spdCoordinateVector x ⬝ᵥ (G *ᵥ spdCoordinateVector y))
    rw [smul_dotProduct,smul_eq_mul,RCLike.conj_to_real]
  definite x hx := by
    by_contra hn
    have hp := hG.2 (spdCoordinateVector x) (fun hz => hn hz)
    exact hp.ne' hx

/-- The rows of an actual native orthonormal basis of xᵀGy constitute
a real matrix taking the given metric to the identity. -/
theorem actualSPD_exists_orthonormal_rows (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) :
    ∃ A : RealMetricMatrix d, pulledCoordinateMetric A G = 1 := by
  let C := actualSPDCoordinateCore G hG
  letI : InnerProductSpace.Core ℝ (SPDCoordinateCarrier d) := C
  letI : NormedAddCommGroup (SPDCoordinateCarrier d) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SPDCoordinateCarrier d) _ _ _ C
  letI H : NormedSpace ℝ (SPDCoordinateCarrier d) :=
    { toModule := spdCoordinateModule d
      norm_smul_le := fun r x => ((InnerProductSpace.Core.toNormedSpaceCore C).norm_smul r x).le }
  letI : InnerProductSpace ℝ (SPDCoordinateCarrier d) :=
    { toNormedSpace := H
      inner := C.inner
      conj_inner_symm := C.conj_inner_symm
      add_left := C.add_left
      smul_left := C.smul_left
      norm_sq_eq_re_inner := fun x => by
        change (Real.sqrt (RCLike.re (C.inner x x)))^2 = RCLike.re (C.inner x x)
        exact Real.sq_sqrt (C.re_inner_nonneg x) }
  have hd : Module.finrank ℝ (SPDCoordinateCarrier d) = d := by
    change Module.finrank ℝ (Fin d → ℝ) = d
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let b := stdOrthonormalBasis ℝ (SPDCoordinateCarrier d)
  let e : Fin d ≃ Fin (Module.finrank ℝ (SPDCoordinateCarrier d)) := finCongr hd.symm
  let u : Fin d → CoordSpace d := fun i => spdCoordinateVector (b (e i))
  refine ⟨Matrix.of u,?_⟩
  change coordinateMetricTupleGram G u = 1
  ext i j
  rw [coordinateMetricTupleGram_entry,Matrix.one_apply]
  change inner ℝ (b (e i)) (b (e j)) = if i=j then 1 else 0
  simp only [b.inner_eq_ite,e.injective.eq_iff]

/-- Actual first-row sign change in positive dimension. -/
def actualMetricFirstRowFlip (d : ℕ) : RealMetricMatrix (d+1) :=
  Matrix.diagonal fun i => if i=(0 : Fin (d+1)) then -1 else 1

theorem actualMetricFirstRowFlip_det (d : ℕ) : (actualMetricFirstRowFlip d).det = -1 := by
  rw [actualMetricFirstRowFlip,Matrix.det_diagonal]
  rw [Finset.prod_eq_single (0 : Fin (d+1)) (fun i _ hi => if_neg hi)
    (fun hi => (hi (Finset.mem_univ _)).elim)]
  simp

theorem actualMetricFirstRowFlip_orthogonal (d : ℕ) :
    actualMetricFirstRowFlip d * (actualMetricFirstRowFlip d)ᵀ = 1 := by
  rw [actualMetricFirstRowFlip,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  have hf : (fun i : Fin (d+1) => (if i=0 then (-1 : ℝ) else 1)*(if i=0 then -1 else 1)) =
      fun _ => 1 := by
    funext i
    by_cases hi : i=0 <;> simp [hi]
  rw [hf,Matrix.diagonal_one]

theorem actualSPD_exists_positive_orthonormal_rows (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) :
    ∃ A : RealMetricMatrix d, 0 < A.det ∧ pulledCoordinateMetric A G = 1 := by
  obtain ⟨A,ha⟩ := actualSPD_exists_orthonormal_rows G hG
  have he : A.det^2 * G.det = 1 := by
    rw [← pulledCoordinateMetric_det A G,ha,Matrix.det_one]
  have hn : A.det ≠ 0 := by
    intro hz
    rw [hz] at he
    norm_num at he
  by_cases hp : 0<A.det
  · exact ⟨A,hp,ha⟩
  · cases d with
    | zero =>
      exfalso
      apply hp
      rw [Matrix.det_isEmpty]
      norm_num
    | succ d =>
      have hneg : A.det<0 := (lt_or_gt_of_ne hn).resolve_right hp
      let J := actualMetricFirstRowFlip d
      have hGram : J * pulledCoordinateMetric A G * Jᵀ = 1 := by
        rw [ha,Matrix.mul_one,actualMetricFirstRowFlip_orthogonal d]
      refine ⟨J*A,?_,?_⟩
      · rw [Matrix.det_mul,actualMetricFirstRowFlip_det d]
        linarith
      · simpa only [pulledCoordinateMetric,Matrix.transpose_mul,Matrix.mul_assoc] using hGram

#print axioms actualSPD_exists_orthonormal_rows
#print axioms actualMetricFirstRowFlip_det
#print axioms actualMetricFirstRowFlip_orthogonal
#print axioms actualSPD_exists_positive_orthonormal_rows
end CannasHarness.Ch17HodgeStar

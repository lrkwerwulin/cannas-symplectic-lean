import CannasHarness.Chapter12ActualPlanePolarMetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The genuine canonical sign and determinant normalization on the
standard real symplectic plane. The original p.70 inequality is
witnessed by positive constant initial data, not taken as a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy

def actualBookPlaneScale (p q c : ℝ) : ℝ := Real.sqrt (actualBookPlaneDet p q c)

def actualBookPlaneP (p q c : ℝ) : BookEnd Plane :=
  (actualBookPlaneScale p q c)⁻¹ • (1:BookEnd Plane)

def actualBookPlaneJ (p q c : ℝ) : BookEnd Plane :=
  actualBookPlaneScale p q c • actualBookPlaneGenerator p q c

theorem actual_book_plane_scale_pos {p q c : ℝ} (hd : 0<actualBookPlaneDet p q c) :
    0<actualBookPlaneScale p q c := Real.sqrt_pos.2 hd

theorem actual_book_plane_scale_sq {p q c : ℝ} (hd : 0<actualBookPlaneDet p q c) :
    (actualBookPlaneScale p q c)^2=actualBookPlaneDet p q c := Real.sq_sqrt hd.le

theorem actual_book_plane_polar_factor_square {p q c : ℝ} (hd : 0<actualBookPlaneDet p q c) :
    actualBookPlaneP p q c*actualBookPlaneP p q c =
      -(actualBookPlaneGenerator p q c*actualBookPlaneGenerator p q c) := by
  rw [actualBookPlaneP,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,←pow_two,
    inv_pow,actual_book_plane_scale_sq hd,actual_book_plane_generator_square p q c hd.ne',neg_neg]

theorem actual_book_plane_polar_J_square {p q c : ℝ} (hd : 0<actualBookPlaneDet p q c) :
    actualBookPlaneJ p q c*actualBookPlaneJ p q c=(-1:BookEnd Plane) := by
  rw [actualBookPlaneJ,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,
    actual_book_plane_scale_sq hd,actual_book_plane_generator_square p q c hd.ne',
    smul_neg,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]

theorem actual_book_plane_polar_J_isometry {p q c : ℝ}
    (hp : 0<p) (hd : 0<actualBookPlaneDet p q c) (u v : Plane) :
    actualBookPlaneMetric p q c (actualBookPlaneJ p q c u) (actualBookPlaneJ p q c v) =
      actualBookPlaneMetric p q c u v := by
  let J := actualBookPlaneJ p q c
  let G := actualBookPlaneMetric p q c
  have hs (x y : Plane) : G (J x) y= -G x (J y) := by
    change G (actualBookPlaneScale p q c • actualBookPlaneGenerator p q c x) y =
      -G x (actualBookPlaneScale p q c • actualBookPlaneGenerator p q c y)
    rw [map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      actual_book_plane_generator_skew p q c hp hd]
    ring
  have he := congrArg (fun L : BookEnd Plane => L v) (actual_book_plane_polar_J_square hd)
  change J (J v)= -v at he
  calc
    _ = -G u (J (J v)) := hs u (J v)
    _ = _ := by rw [he,map_neg,neg_neg]

def actualBookPlanePolarData (p q c : ℝ) (hp : 0<p) (hd : 0<actualBookPlaneDet p q c) :
    ActualBookPolarData (actualBookPlaneMetric p q c) actualBookPlaneOmega where
  generator := actualBookPlaneGenerator p q c
  positiveFactor := actualBookPlaneP p q c
  complex := actualBookPlaneJ p q c
  realizes := actual_book_plane_generator_realizes_omega p q c hd.ne'
  factor := by
    have hk := (actual_book_plane_scale_pos hd).ne'
    rw [actualBookPlaneP,actualBookPlaneJ,smul_mul_assoc,mul_smul_comm,one_mul,
      smul_smul,inv_mul_cancel₀ hk,one_smul]
  commute := by
    have hk := (actual_book_plane_scale_pos hd).ne'
    simp only [actualBookPlaneP,actualBookPlaneJ,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,smul_smul,inv_mul_cancel₀ hk,mul_inv_cancel₀ hk,one_smul]
  generator_skew := actual_book_plane_generator_skew p q c hp hd
  root_sq := actual_book_plane_polar_factor_square hd
  factor_positive := by
    intro x hx
    change 0 < actualBookPlaneMetric p q c ((actualBookPlaneScale p q c)⁻¹ • x) x
    rw [map_smul,smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (actual_book_plane_scale_pos hd))
      ((actual_book_plane_metric_positive_iff p q c).2 ⟨hp,hd⟩|>.2 x hx)
  factor_selfAdjoint := by
    intro x y
    change actualBookPlaneMetric p q c ((actualBookPlaneScale p q c)⁻¹ • x) y =
      actualBookPlaneMetric p q c x ((actualBookPlaneScale p q c)⁻¹ • y)
    rw [map_smul,smul_apply,map_smul]
  complex_sq := actual_book_plane_polar_J_square hd
  complex_isometry := actual_book_plane_polar_J_isometry hp hd

theorem actual_book_plane_polar_is_unique {p q c : ℝ} (hp : 0<p) (hd : 0<actualBookPlaneDet p q c)
    (P : ActualBookPolarData (actualBookPlaneMetric p q c) actualBookPlaneOmega) :
    P.generator=actualBookPlaneGenerator p q c ∧
      P.positiveFactor=actualBookPlaneP p q c ∧ P.complex=actualBookPlaneJ p q c := by
  have hG := (actual_book_plane_metric_positive_iff p q c).2 ⟨hp,hd⟩
  have hA : P.generator=actualBookPlaneGenerator p q c := by
    apply ContinuousLinearMap.ext
    intro x
    apply book_metric_pairing_separates hG
    intro y
    exact (P.realizes x y).symm.trans (actual_book_plane_generator_realizes_omega p q c hd.ne' x y)
  let k := actualBookPlaneScale p q c
  have hk : 0<k := actual_book_plane_scale_pos hd
  have hsq : P.positiveFactor*P.positiveFactor=(k⁻¹)^2 • (1:BookEnd Plane) := by
    rw [P.root_sq,hA,actual_book_plane_generator_square p q c hd.ne',neg_neg,inv_pow]
    change (actualBookPlaneDet p q c)⁻¹ • (1:BookEnd Plane)=
      ((actualBookPlaneScale p q c)^2)⁻¹ • (1:BookEnd Plane)
    rw [actual_book_plane_scale_sq hd]
  have hP : P.positiveFactor=k⁻¹ • (1:BookEnd Plane) :=
    book_positive_square_root_scalar_unique hG P.factor_positive (inv_pos.2 hk) hsq
  refine ⟨hA,hP,?_⟩
  have he : actualBookPlaneGenerator p q c = k⁻¹ • P.complex := by
    rw [← hA,P.factor,hP,smul_mul_assoc,one_mul]
  calc
    P.complex = (k*k⁻¹) • P.complex := by rw [mul_inv_cancel₀ hk.ne',one_smul]
    _ = k • (k⁻¹ • P.complex) := (smul_smul _ _ _).symm
    _ = _ := congrArg (fun A : BookEnd Plane => k • A) he.symm

theorem actual_book_plane_induced_metric_exact {p q c : ℝ} (hp : 0<p) (hd : 0<actualBookPlaneDet p q c)
    (u v : Plane) :
    actualBookPlaneOmega u (actualBookPlaneJ p q c v) =
      actualBookPlaneMetric p q c u v / actualBookPlaneScale p q c := by
  have h := book_polar_induced_equals_factor (actualBookPlanePolarData p q c hp hd) u v
  change actualBookPlaneOmega u (actualBookPlaneJ p q c v) =
    actualBookPlaneMetric p q c ((actualBookPlaneScale p q c)⁻¹ • u) v at h
  rw [h,map_smul,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem actual_book_plane_induced_metric_is_positive {p q c : ℝ} (hp : 0<p)
    (hd : 0<actualBookPlaneDet p q c) :
    BookPositiveMetric (actualBookPlaneOmega.flip.comp (actualBookPlaneJ p q c)).flip := by
  have hG := (actual_book_plane_metric_positive_iff p q c).2 ⟨hp,hd⟩
  refine ⟨?_,?_⟩
  · intro u v
    change actualBookPlaneOmega u (actualBookPlaneJ p q c v) =
      actualBookPlaneOmega v (actualBookPlaneJ p q c u)
    rw [actual_book_plane_induced_metric_exact hp hd,actual_book_plane_induced_metric_exact hp hd,hG.1 u v]
  · intro u hu
    change 0 < actualBookPlaneOmega u (actualBookPlaneJ p q c u)
    rw [actual_book_plane_induced_metric_exact hp hd]
    exact div_pos (hG.2 u hu) (actual_book_plane_scale_pos hd)

theorem actual_book_plane_induced_initial_iff_determinant_one {p q c : ℝ} (hp : 0<p)
    (hd : 0<actualBookPlaneDet p q c) :
    (∀ u v : Plane, actualBookPlaneOmega u (actualBookPlaneJ p q c v)=actualBookPlaneMetric p q c u v)
      ↔ actualBookPlaneDet p q c=1 := by
  constructor
  · intro h
    let P := actualBookPlanePolarData p q c hp hd
    have hpola := (book_polar_induced_initial_iff_factor_identity
      ((actual_book_plane_metric_positive_iff p q c).2 ⟨hp,hd⟩) P).1 h
    have hi := congrArg (fun L : BookEnd Plane => (L (1,0)).1) hpola
    change (actualBookPlaneScale p q c)⁻¹*1=1 at hi
    rw [mul_one,← inv_one] at hi
    have hk := inv_injective hi
    have hF := actual_book_plane_scale_sq hd
    rw [hk,one_pow] at hF
    exact hF.symm
  · intro h u v
    rw [actual_book_plane_induced_metric_exact hp hd,actualBookPlaneScale,h,Real.sqrt_one,div_one]

theorem actual_book_plane_twice_standard_witness :
    let G := actualBookPlaneMetric 2 2 0
    let J := actualBookPlaneJ 2 2 0
    let e : Plane := (1,0)
    BookPositiveMetric G ∧ J*J=(-1:BookEnd Plane) ∧
      actualBookPlaneOmega e (J e)=1 ∧ G e e=2 := by
  have hp : 0<(2:ℝ) := by norm_num
  have hd : 0<actualBookPlaneDet 2 2 0 := by norm_num [actualBookPlaneDet]
  have hS : actualBookPlaneScale 2 2 0=2 := by
    unfold actualBookPlaneScale
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<2)).2
    norm_num [actualBookPlaneDet]
  refine ⟨(actual_book_plane_metric_positive_iff 2 2 0).2 ⟨hp,hd⟩,
    actual_book_plane_polar_J_square hd,?_,?_⟩
  · rw [actual_book_plane_induced_metric_exact hp hd, hS]
    norm_num [actual_book_plane_metric_value]
  · norm_num [actual_book_plane_metric_value]

theorem actual_book_plane_witness_data_are_constant_smooth :
    ContDiff ℝ ∞ (fun _ : Plane => actualBookPlaneMetric 2 2 0) ∧
      ContDiff ℝ ∞ (fun _ : Plane => actualBookPlaneOmega) ∧
      ContDiff ℝ ∞ (fun _ : Plane => actualBookPlaneJ 2 2 0) :=
  ⟨contDiff_const,contDiff_const,contDiff_const⟩

#print axioms actual_book_plane_polar_J_square
#print axioms actual_book_plane_polar_J_isometry
#print axioms actual_book_plane_polar_is_unique
#print axioms actual_book_plane_induced_metric_exact
#print axioms actual_book_plane_induced_metric_is_positive
#print axioms actual_book_plane_induced_initial_iff_determinant_one
#print axioms actual_book_plane_twice_standard_witness
#print axioms actual_book_plane_witness_data_are_constant_smooth
end CannasHarness.Smooth.Ch12BookPolarMetricDiscrepancy

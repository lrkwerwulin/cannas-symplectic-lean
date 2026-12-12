import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Sqrt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5600000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27CriticalSlices

variable {F N P : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Literal product of OPEN balls in genuine signed Morse coordinates. -/
def signedCriticalBox (r : ℝ) : Set (F × N × P) :=
  ball (0 : F) r ×ˢ ball (0 : N) r ×ˢ ball (0 : P) r

/-- Actual rank-free quadratic function with literal half-Hessian sign. -/
def signedQuadraticValue (z : F × N × P) : ℝ := ‖z.2.2‖^2 - ‖z.2.1‖^2

/-- Literal one level of signed quadratic function in the original box. -/
def signedCriticalSlice (r h : ℝ) : Set (F × N × P) :=
  {z ∈ signedCriticalBox r | signedQuadraticValue z = h}

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P] in
theorem signedCriticalBox_isOpen (r : ℝ) :
    IsOpen (signedCriticalBox (F := F) (N := N) (P := P) r) :=
  isOpen_ball.prod (isOpen_ball.prod isOpen_ball)

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P] in
theorem signedCriticalBox_eq_ball (r : ℝ) :
    signedCriticalBox (F := F) (N := N) (P := P) r = ball 0 r := by
  unfold signedCriticalBox
  rw [ball_prod_same,ball_prod_same]
  rfl

/-- Paths in true products with no local-product assumption. -/
theorem pathConnected_actual_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (ha : IsPathConnected A) (hb : IsPathConnected B) :
    IsPathConnected (A ×ˢ B) := by
  apply isPathConnected_iff.mpr
  refine ⟨ha.nonempty.prod hb.nonempty,?_⟩
  intro x hx y hy
  obtain ⟨γ,hγ⟩ := ha.joinedIn x.1 hx.1 y.1 hy.1
  obtain ⟨η,hη⟩ := hb.joinedIn x.2 hx.2 y.2 hy.2
  exact ⟨γ.prod η,fun t => ⟨hγ t,hη t⟩⟩

private theorem actual_mem_ball_zero_norm {X : Type*} [NormedAddCommGroup X] {x : X} {r : ℝ} :
    x ∈ ball (0 : X) r ↔ ‖x‖ < r := by rw [mem_ball_iff_norm,sub_zero]

/-- At the exact critical level the literal slice is star convex.
Both signed vectors shrink together, preserving their squared norm
equality; the fixed-tangent ball shrinks at the same time. -/
theorem signedCriticalSlice_zero_isPathConnected (r : ℝ) (hr : 0 < r) :
    IsPathConnected (signedCriticalSlice (F := F) (N := N) (P := P) r 0) := by
  let S := signedCriticalSlice (F := F) (N := N) (P := P) r 0
  have hstar : StarConvex ℝ (0 : F × N × P) S := by
    intro z hz a b _ha hb hab
    have hc : b ≤ 1 := by linarith
    have hn (q : ℝ) (hq : 0 ≤ q) (hqr : q < r) : b*q < r :=
      (mul_le_of_le_one_left hq hc).trans_lt hqr
    obtain ⟨⟨hx,hu,hv⟩,hq⟩ := hz
    rw [smul_zero,zero_add]
    change ((b • z.1,b • z.2.1,b • z.2.2) ∈ signedCriticalBox r) ∧
      (‖b • z.2.2‖^2 - ‖b • z.2.1‖^2 = 0)
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · apply actual_mem_ball_zero_norm.mpr
      rw [norm_smul_of_nonneg hb]
      exact hn _ (norm_nonneg _) (actual_mem_ball_zero_norm.mp hx)
    · apply actual_mem_ball_zero_norm.mpr
      rw [norm_smul_of_nonneg hb]
      exact hn _ (norm_nonneg _) (actual_mem_ball_zero_norm.mp hu)
    · apply actual_mem_ball_zero_norm.mpr
      rw [norm_smul_of_nonneg hb]
      exact hn _ (norm_nonneg _) (actual_mem_ball_zero_norm.mp hv)
    · rw [norm_smul_of_nonneg hb,norm_smul_of_nonneg hb,mul_pow,mul_pow,← mul_sub]
      change ‖z.2.2‖^2-‖z.2.1‖^2=0 at hq
      rw [hq,mul_zero]
  exact hstar.isPathConnected ⟨⟨mem_ball_self hr,mem_ball_self hr,mem_ball_self hr⟩,by
    change ‖(0 : P)‖^2-‖(0 : N)‖^2=0
    simp only [norm_zero,sub_self]⟩

/-- Actual continuous radial parametrization of a positive slice. -/
def positiveSliceParam (h : ℝ) (z : F × N × P) : F × N × P :=
  (z.1,z.2.1,Real.sqrt (h+‖z.2.1‖^2) • z.2.2)

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
theorem positiveSliceParam_continuous (h : ℝ) :
    Continuous (positiveSliceParam (F := F) (N := N) (P := P) h) := by
  have hu : Continuous (fun z : F × N × P => z.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun z : F × N × P => z.2.2) := continuous_snd.comp continuous_snd
  exact continuous_fst.prodMk (hu.prodMk
    ((Real.continuous_sqrt.comp (continuous_const.add (hu.norm.pow 2))).smul hv))

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
/-- Full equality of the positive slice with the actual radial image,
not merely inclusion. The squared radius leaves EXACT room for the
negative coordinate. The positive vector is divided by its actual
nonzero norm to obtain its unit-sphere preimage. -/
theorem signedCriticalSlice_pos_eq_image (r h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (hs : h < r^2) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h =
      positiveSliceParam h '' (ball (0 : F) r ×ˢ ball (0 : N) (Real.sqrt (r^2-h)) ×ˢ sphere (0 : P) 1) := by
  ext z
  have hrs : 0 < r^2-h := sub_pos.mpr hs
  constructor
  · intro hz
    obtain ⟨⟨hx,hu,hv⟩,hval⟩ := hz
    have hval' : ‖z.2.2‖^2 = h+‖z.2.1‖^2 := by
      change ‖z.2.2‖^2 - ‖z.2.1‖^2 = h at hval
      linarith
    have hvlt : ‖z.2.2‖ < r := actual_mem_ball_zero_norm.mp hv
    have hv2 : ‖z.2.2‖^2 < r^2 := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hvlt
    have hus : ‖z.2.1‖ < Real.sqrt (r^2-h) := by
      apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hrs.le]
      linarith
    have hvpos : 0 < ‖z.2.2‖ := by
      by_contra! hn
      have hzero : ‖z.2.2‖ = 0 := le_antisymm hn (norm_nonneg _)
      rw [hzero] at hval'
      nlinarith [sq_nonneg ‖z.2.1‖]
    let ξ := ‖z.2.2‖⁻¹ • z.2.2
    have hξ : ξ ∈ sphere (0 : P) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [ξ]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hvpos.le),inv_mul_cancel₀ hvpos.ne']
    refine ⟨(z.1,z.2.1,ξ),⟨hx,actual_mem_ball_zero_norm.mpr hus,hξ⟩,?_⟩
    change (z.1,z.2.1,Real.sqrt (h+‖z.2.1‖^2) • ξ) = z
    have hsqrt : Real.sqrt (h+‖z.2.1‖^2) = ‖z.2.2‖ := by rw [← hval',Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt]
    dsimp [ξ]
    rw [smul_smul,mul_inv_cancel₀ hvpos.ne',one_smul]
  · rintro ⟨w,⟨hx,hu,hv⟩,rfl⟩
    have hw : ‖w.2.1‖ < Real.sqrt (r^2-h) := actual_mem_ball_zero_norm.mp hu
    have hw2 : ‖w.2.1‖^2 < r^2-h := by
      have k := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw
      rwa [Real.sq_sqrt hrs.le] at k
    have hqnon : 0 ≤ h+‖w.2.1‖^2 := by positivity
    have hnorm : ‖Real.sqrt (h+‖w.2.1‖^2) • w.2.2‖ = Real.sqrt (h+‖w.2.1‖^2) := by
      rw [norm_smul_of_nonneg (Real.sqrt_nonneg _),mem_sphere_zero_iff_norm.mp hv,mul_one]
    refine ⟨⟨hx,actual_mem_ball_zero_norm.mpr ?_,actual_mem_ball_zero_norm.mpr ?_⟩,?_⟩
    · change ‖w.2.1‖ < r
      apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
      linarith
    · change ‖Real.sqrt (h+‖w.2.1‖^2) • w.2.2‖ < r
      rw [hnorm]
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hr.le).mp
      rw [Real.sq_sqrt hqnon]
      linarith
    · change ‖Real.sqrt (h+‖w.2.1‖^2) • w.2.2‖^2-‖w.2.1‖^2=h
      rw [hnorm,Real.sq_sqrt hqnon,add_sub_cancel_right]

/-- Every actual positive level sufficiently near the central one is
path connected when the positive model has real rank > 1. -/
theorem signedCriticalSlice_pos_isPathConnected (r h : ℝ) (hr : 0 < r)
    (hh : 0 < h) (hs : h < r^2) (hP : 1 < Module.rank ℝ P) :
    IsPathConnected (signedCriticalSlice (F := F) (N := N) (P := P) r h) := by
  rw [signedCriticalSlice_pos_eq_image r h hr hh hs]
  exact (pathConnected_actual_prod (isPathConnected_ball hr)
    (pathConnected_actual_prod (isPathConnected_ball (Real.sqrt_pos.mpr (sub_pos.mpr hs)))
      (isPathConnected_sphere hP (0 : P) (by norm_num : (0 : ℝ) ≤ 1)))).image
        (positiveSliceParam_continuous h)

#print axioms signedCriticalBox_eq_ball
#print axioms signedCriticalBox_isOpen
#print axioms pathConnected_actual_prod
#print axioms signedCriticalSlice_zero_isPathConnected
#print axioms positiveSliceParam_continuous
#print axioms signedCriticalSlice_pos_eq_image
#print axioms signedCriticalSlice_pos_isPathConnected
end CannasHarness.Smooth.Ch27CriticalSlices

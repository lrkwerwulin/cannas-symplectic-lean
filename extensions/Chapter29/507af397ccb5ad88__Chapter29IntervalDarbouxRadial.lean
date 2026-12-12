import CannasHarness.Chapter29IntervalMomentFibers

/-!
# Explicit radial disk coordinates for the actual interval quotient

The source radius is determined by the original interval length. Both
maps and both inverse identities are constructed, including at zero.
Nothing assumes a Darboux chart or a local inverse.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29IntervalDarbouxRadial
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalLocalSymplectic

def radiusSquared (a b : ℝ) : ℝ := (b-a)/Real.pi

def diskDomain (a b : ℝ) : Set ℂ := {z | ‖z‖^2 < radiusSquared a b}

def flatten (a b : ℝ) (w : ℂ) : ℂ := (scale a b w : ℂ)*w

def diskRoot (a b : ℝ) (z : ℂ) : ℝ := Real.sqrt (radiusSquared a b-‖z‖^2)

def unflatten (a b : ℝ) (z : ℂ) : ℂ := z/(diskRoot a b z : ℂ)

theorem radiusSquared_pos {a b : ℝ} (hab : a < b) : 0 < radiusSquared a b :=
  div_pos (sub_pos.mpr hab) Real.pi_pos

theorem diskRoot_pos {a b : ℝ} {z : ℂ} (hz : z ∈ diskDomain a b) :
    0 < diskRoot a b z := Real.sqrt_pos.mpr (sub_pos.mpr hz)

theorem diskDomain_isOpen (a b : ℝ) : IsOpen (diskDomain a b) :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

theorem diskDomain_eq_ball (a b : ℝ) :
    diskDomain a b = Metric.ball 0 (Real.sqrt (radiusSquared a b)) := by
  ext z
  rw [Metric.mem_ball,dist_zero_right]
  exact (Real.lt_sqrt (norm_nonneg z)).symm

@[simp] theorem zero_mem_diskDomain {a b : ℝ} (hab : a < b) :
    (0 : ℂ) ∈ diskDomain a b := by simpa [diskDomain] using radiusSquared_pos hab

@[simp] theorem flatten_zero (a b : ℝ) : flatten a b 0 = 0 := by simp [flatten]
@[simp] theorem unflatten_zero (a b : ℝ) : unflatten a b 0 = 0 := by simp [unflatten]

theorem flatten_norm_sq {a b : ℝ} (hab : a < b) (w : ℂ) :
    ‖flatten a b w‖^2 = (scale a b w)^2*‖w‖^2 := by
  rw [flatten,norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos hab w).le,mul_pow]

theorem flatten_gap {a b : ℝ} (hab : a < b) (w : ℂ) :
    radiusSquared a b-‖flatten a b w‖^2 = (scale a b w)^2 := by
  rw [flatten_norm_sq hab]
  have h := scale_sq_denominator hab w
  rw [denominator_eq] at h
  change (scale a b w)^2*(1+‖w‖^2) = radiusSquared a b at h
  nlinarith

theorem flatten_mem_diskDomain {a b : ℝ} (hab : a < b) (w : ℂ) :
    flatten a b w ∈ diskDomain a b := by
  have h := flatten_gap hab w
  change ‖flatten a b w‖^2 < radiusSquared a b
  nlinarith [sq_pos_of_pos (scale_pos hab w)]

@[simp] theorem diskRoot_flatten {a b : ℝ} (hab : a < b) (w : ℂ) :
    diskRoot a b (flatten a b w) = scale a b w := by
  rw [diskRoot,flatten_gap hab,Real.sqrt_sq (scale_pos hab w).le]

@[simp] theorem unflatten_flatten {a b : ℝ} (hab : a < b) (w : ℂ) :
    unflatten a b (flatten a b w) = w := by
  rw [unflatten,diskRoot_flatten hab,flatten]
  exact mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.mpr (scale_pos hab w).ne')

theorem diskRoot_sq {a b : ℝ} {z : ℂ} (hz : z ∈ diskDomain a b) :
    (diskRoot a b z)^2 = radiusSquared a b-‖z‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr hz.le)

theorem scale_unflatten {a b : ℝ} {z : ℂ} (hz : z ∈ diskDomain a b) :
    scale a b (unflatten a b z) = diskRoot a b z := by
  have hr := diskRoot_pos hz
  have hr2 := diskRoot_sq hz
  have hn : ‖unflatten a b z‖^2 = ‖z‖^2/(diskRoot a b z)^2 := by
    rw [unflatten,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow]
  have hratio : radiusSquared a b/(1+‖unflatten a b z‖^2) = (diskRoot a b z)^2 := by
    rw [hn]
    field_simp [hr.ne']
    nlinarith
  change Real.sqrt (radiusSquared a b/(1+‖unflatten a b z‖^2)) = _
  rw [hratio,Real.sqrt_sq hr.le]

@[simp] theorem flatten_unflatten {a b : ℝ} {z : ℂ} (hz : z ∈ diskDomain a b) :
    flatten a b (unflatten a b z) = z := by
  rw [flatten,scale_unflatten hz,unflatten]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (diskRoot_pos hz).ne')

theorem contDiff_flatten {a b : ℝ} (hab : a < b) : ContDiff ℝ ∞ (flatten a b) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_scale hab)).mul contDiff_id

theorem contDiffOn_diskRoot (a b : ℝ) : ContDiffOn ℝ ∞ (diskRoot a b) (diskDomain a b) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℂ ↦ radiusSquared a b-‖z‖^2) (diskDomain a b) :=
    contDiffOn_const.sub (contDiff_norm_sq ℂ).contDiffOn
  exact h.sqrt (fun z hz ↦ (sub_pos.mpr hz).ne')

theorem contDiffOn_unflatten (a b : ℝ) : ContDiffOn ℝ ∞ (unflatten a b) (diskDomain a b) := by
  have hi := (contDiffOn_diskRoot a b).inv (fun z hz ↦ (diskRoot_pos hz).ne')
  have hI : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z) (diskDomain a b) := contDiffOn_id
  convert! hi.smul hI using 1
  funext z
  change z/(diskRoot a b z : ℂ) = (diskRoot a b z)⁻¹ • z
  simp only [div_eq_mul_inv,Complex.real_smul,Complex.ofReal_inv,mul_comm]

/-- Actual native smooth disk-to-affine-coordinate equivalence. -/
def radialDiskChart {a b : ℝ} (hab : a < b) : OpenPartialHomeomorph ℂ ℂ where
  toFun := unflatten a b
  invFun := flatten a b
  source := diskDomain a b
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := flatten_mem_diskDomain hab w
  left_inv' _ hz := flatten_unflatten hz
  right_inv' w _ := unflatten_flatten hab w
  open_source := diskDomain_isOpen a b
  open_target := isOpen_univ
  continuousOn_toFun := (contDiffOn_unflatten a b).continuousOn
  continuousOn_invFun := (contDiff_flatten hab).continuous.continuousOn

@[simp] theorem radialDiskChart_source {a b : ℝ} (hab : a < b) :
    (radialDiskChart hab).source = diskDomain a b := rfl
@[simp] theorem radialDiskChart_target {a b : ℝ} (hab : a < b) :
    (radialDiskChart hab).target = univ := rfl

/-- The radial change commutes with every actual complex unit character. -/
theorem unflatten_mul_unit {a b : ℝ} (s z : ℂ) (hs : ‖s‖ = 1) :
    unflatten a b (s*z) = s*unflatten a b z := by
  have hr : diskRoot a b (s*z) = diskRoot a b z := by simp [diskRoot,hs]
  simp only [unflatten,hr]
  ring

end CannasHarness.Chapter29IntervalDarbouxRadial

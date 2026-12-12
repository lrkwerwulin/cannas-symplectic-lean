import CannasHarness.Chapter11HoferNativeLogPolarChangeOfVariables

/-! The genuine Euclidean round Cartesian disk in the existing
two-coordinate plane, not a product-norm square. One positively
oriented parameter turn and its shrinking annular domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeDisk
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn

def nativeHoferRadiusSq (z : P) : ℝ := z.1^2+z.2^2

def nativeHoferRoundDisk (r : ℝ) : Set P := {z|nativeHoferRadiusSq z<r^2}
def nativeHoferRoundClosedDisk (r : ℝ) : Set P := {z|nativeHoferRadiusSq z≤r^2}

theorem native_hofer_radius_sq_continuous : Continuous nativeHoferRadiusSq :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

theorem native_hofer_round_disk_isOpen (r : ℝ) : IsOpen (nativeHoferRoundDisk r) :=
  isOpen_lt native_hofer_radius_sq_continuous continuous_const

theorem native_hofer_round_closed_disk_isClosed (r : ℝ) : IsClosed (nativeHoferRoundClosedDisk r) :=
  isClosed_le native_hofer_radius_sq_continuous continuous_const

theorem native_hofer_round_disk_subset_closed (r : ℝ) :
    nativeHoferRoundDisk r⊆nativeHoferRoundClosedDisk r :=
  fun _ hz=>(show nativeHoferRadiusSq _ < r^2 from hz).le

theorem native_hofer_round_closed_disk_isCompact {r : ℝ} (hr : 0≤r) :
    IsCompact (nativeHoferRoundClosedDisk r) := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-r) r×ˢIcc (-r) r)).of_isClosed_subset
    (native_hofer_round_closed_disk_isClosed r)
  intro z hz
  change z.1^2+z.2^2≤r^2 at hz
  have h₁ : z.1^2≤r^2 := by linarith [sq_nonneg z.2]
  have h₂ : z.2^2≤r^2 := by linarith [sq_nonneg z.1]
  have abs_bound {x : ℝ} (hx : x^2≤r^2) : x∈Icc (-r) r := by
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rwa [sq_abs]
  exact ⟨abs_bound h₁,abs_bound h₂⟩

def nativeHoferCircleVelocity (r t : ℝ) : P :=
  nativeHoferQuarterTurn (k • nativeHoferCircle r t)

theorem native_hofer_circle_velocity_hasDerivAt (r t : ℝ) :
    HasDerivAt (nativeHoferCircle r) (nativeHoferCircleVelocity r t) t := by
  let θ := fun w : ℝ=>k*w-Real.pi
  have hθ : HasDerivAt θ k t := by
    have h := ((hasDerivAt_id t).const_mul k).sub_const Real.pi
    change HasDerivAt θ (k*1) t at h
    rwa [mul_one] at h
  have h := (hθ.cos.const_mul r).prodMk (hθ.sin.const_mul r)
  have h' : HasDerivAt (nativeHoferCircle r)
      (r*(-Real.sin (θ t)*k),r*(Real.cos (θ t)*k)) t := h
  have he : (r*(-Real.sin (θ t)*k),r*(Real.cos (θ t)*k))=nativeHoferCircleVelocity r t := by
    apply Prod.ext
    · change r*(-Real.sin (θ t)*k)= -(k*(r*Real.sin (θ t)))
      ring
    · change r*(Real.cos (θ t)*k)=k*(r*Real.cos (θ t))
      ring
  exact he ▸ h'

theorem native_hofer_circle_velocity_continuous :
    Continuous (fun z : P=>nativeHoferCircleVelocity z.1 z.2) := by
  have h := native_hofer_circle_smooth.continuous.const_smul k
  exact h.snd.neg.prodMk h.fst

theorem native_hofer_circle_velocity_zero (t : ℝ) : nativeHoferCircleVelocity 0 t=0 := by
  change (-(k*(0*Real.sin (k*t-Real.pi))),k*(0*Real.cos (k*t-Real.pi)))=(0,0)
  simp

theorem native_hofer_circle_radius_sq (r t : ℝ) : nativeHoferRadiusSq (nativeHoferCircle r t)=r^2 := by
  let θ := k*t-Real.pi
  change (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2
  calc
    _=r^2*(Real.cos θ^2+Real.sin θ^2) := by ring
    _=_ := by rw [Real.cos_sq_add_sin_sq,mul_one]

theorem native_hofer_circle_in_closed_disk (r t : ℝ) :
    nativeHoferCircle r t∈nativeHoferRoundClosedDisk r :=
  (native_hofer_circle_radius_sq r t).le

theorem native_hofer_log_radius_mem_iff (s₁ : ℝ) (z : P) :
    nativeHoferLogPolar z∈nativeHoferRoundDisk (Real.exp (k*s₁))↔z.1<s₁ := by
  change nativeHoferRadiusSq (nativeHoferCircle (Real.exp (k*z.1)) z.2) <
    (Real.exp (k*s₁))^2 ↔ _
  rw [native_hofer_circle_radius_sq,sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_lt_exp,mul_lt_mul_iff_right₀ native_hofer_turn_pos]

/-- These actual polar rectangles omit both the outer circle and
the null angular seam. We use true open disks in the limit. -/
def nativeHoferOpenAnnulusWindow (s₁ : ℝ) (n : ℕ) : Set P :=
  Ioo (s₁-(n:ℝ)) s₁ ×ˢ Ioo (0:ℝ) 1

def nativeHoferAnnulusImage (s₁ : ℝ) (n : ℕ) : Set P :=
  nativeHoferLogPolar '' (nativeHoferOpenAnnulusWindow s₁ n)

theorem native_hofer_open_annulus_window_measurable (s₁ : ℝ) (n : ℕ) :
    MeasurableSet (nativeHoferOpenAnnulusWindow s₁ n) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem native_hofer_open_annulus_window_slit (s₁ : ℝ) (n : ℕ) :
    nativeHoferOpenAnnulusWindow s₁ n ⊆ nativeHoferLogSlitStrip :=
  Set.prod_mono (subset_univ _) Subset.rfl

theorem native_hofer_annulus_image_measurable (s₁ : ℝ) (n : ℕ) :
    MeasurableSet (nativeHoferAnnulusImage s₁ n) :=
  measurable_image_of_fderivWithin (native_hofer_open_annulus_window_measurable s₁ n)
    (fun z _=>(native_hofer_log_polar_hasFDerivAt z).hasFDerivWithinAt)
    (native_hofer_log_polar_injOn.mono (native_hofer_open_annulus_window_slit s₁ n))

theorem native_hofer_annulus_image_mono (s₁ : ℝ) : Monotone (nativeHoferAnnulusImage s₁) := by
  intro n m hnm
  have hnm' : (n:ℝ)≤m := Nat.cast_le.mpr hnm
  exact image_mono (Set.prod_mono (Ioo_subset_Ioo_left (sub_le_sub_left hnm' _)) Subset.rfl)

theorem native_hofer_annulus_image_subset (s₁ : ℝ) (n : ℕ) :
    nativeHoferAnnulusImage s₁ n⊆nativeHoferRoundDisk (Real.exp (k*s₁))∩polarCoord.source := by
  rintro p ⟨z,hz,rfl⟩
  refine ⟨(native_hofer_log_radius_mem_iff s₁ z).mpr hz.1.2,?_⟩
  rw [←native_hofer_log_polar_image]
  exact ⟨z,native_hofer_open_annulus_window_slit s₁ n hz,rfl⟩

theorem native_hofer_annulus_image_exhaust (s₁ : ℝ) :
    (⋃ n,nativeHoferAnnulusImage s₁ n)=nativeHoferRoundDisk (Real.exp (k*s₁))∩polarCoord.source := by
  refine Subset.antisymm (iUnion_subset (native_hofer_annulus_image_subset s₁)) ?_
  intro p hp
  have h := hp.2
  rw [←native_hofer_log_polar_image] at h
  obtain ⟨z,hz,hpZ⟩ := h
  have hz₁ : z.1<s₁ := (native_hofer_log_radius_mem_iff s₁ z).mp (hpZ ▸ hp.1)
  obtain ⟨n,hn⟩ := exists_nat_gt (s₁-z.1)
  refine mem_iUnion.mpr ⟨n,z,⟨⟨?_,hz₁⟩,hz.2⟩,hpZ⟩
  change s₁-(n:ℝ)<z.1
  linarith

theorem native_hofer_annulus_image_exhaust_ae (s₁ : ℝ) :
    (⋃ n,nativeHoferAnnulusImage s₁ n)=ᵐ[(volume:Measure P)] nativeHoferRoundDisk (Real.exp (k*s₁)) := by
  rw [native_hofer_annulus_image_exhaust]
  exact ((EventuallyEq.rfl : nativeHoferRoundDisk (Real.exp (k*s₁))=ᵐ[volume] _).inter
    polarCoord_source_ae_eq_univ).trans (EventuallyEq.of_eq (inter_univ _))

#print axioms native_hofer_round_closed_disk_isCompact
#print axioms native_hofer_circle_velocity_hasDerivAt
#print axioms native_hofer_annulus_image_exhaust_ae
end CannasHarness.Smooth.Ch11HoferNativeDisk
